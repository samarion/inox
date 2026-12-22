/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Reflect
import Inox.Joined.ArgKinds

/-!
# Where the applications of a lambda fail

An application of a closure that applies the code of a lambda has no value exactly where the
lowered body of the lambda has none (`LamCode.FailsAs`), for a body whose lowering has a value only
where it has one (`reflB`), at arguments that values of the input are lowered to.

Neither premise can go. The lambda `y => let x = 1 / 0 in y` has the lowered body `y`, which always
has a value, and its applications have none. And an application to an integer that is the code of
no function value has no value, as the graph of the link answers none, where the body may ignore
that argument. `lamArgsB` gives the second premise from the types of the arguments, where these have
no function values (`Inox/Joined/ArgKinds.lean`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge Inox.FMono Inox.Extend Inox.Rules
open Smtm Eo SmtEval

set_option linter.unusedSectionVars false

section
variable [FunTyping]

theorem vks_length {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {ks : List LK} {vs vs' : List Value}, VKs K C ks vs vs' CT → vs.length = vs'.length
  | [], [], [], _ => rfl
  | _ :: _, _ :: _, _ :: _, h => by
    simp only [VKs] at h
    simp [vks_length h.2]
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [VKs] at h

/-- A function value is lowered to a code of its class that `CT` accepts. -/
theorem vk_code_of {K : Id → Option Id} {C : Codes} {CT : DCodes} {h : Id} {ps : List Param}
    {b : Expr} {env : Env} {j : Int} {B : Value → Prop} (hj : codesAt CT h C j = some B)
    (hB : B (.ClosureV ps b env)) : VK K C (.code h) (.ClosureV ps b env) (.IntV j) CT := by
  obtain ⟨⟨B', hj, hB⟩, hp⟩ := codesAt_inv hj hB
  refine vk_code.mpr ⟨.code hj hB, hp.imp id fun hp => .code fun _ _ _ _ hv he => ?_⟩
  cases he
  cases hv
  exact hp

variable {cd : Ty → Value → Int}

/-- **An application of the code of a lambda has a value exactly where its lowered body does**, at
arguments `ws` that values `xs` of the input are lowered to. The body `b0` of the lambda has a value
only where `b` has one, and has one where `b'` does: bodies that the steps of its simplification
give. -/
theorem answer_iff {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hC : ClassCodes O R.program cd) {D D' : List Data}
    {G : Graph} {P : Program} (hG : G = appGraph cd O R L (codesT O R.program cd) D')
    (hsim : LinkSim G O P R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L))
    {F F' : Id → Option (List Id × Expr)} (hF : Defines noGraph R.program F)
    (hF' : Defines G P F') {q : LamCode} {h : Id}
    {ps : List Param} {b0 b b' : Expr} {Γ : Id → Option (Expr × LK)} {xs0 : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    (hl : LamLow R L D q h ps b Γ xs0 Ts U ks k) (hA : appReflB R L h = true)
    (hr : reflB (L.sig R) (appReflB R L) F F' 1000
      (lamBodyCtx Γ (param_ids ps) (xs0.map Prod.fst) ks) b' (Inox.Bridge.bodyOf q.eq) = true)
    (hlen : ps.length = xs0.length)
    {vs : List Binding} {i : Int}
    {B : Value → Prop} (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) i = some B)
    (hB : B (.ClosureV ps b0 (.Env [] vs))) (hcd : CodeTy O R L h (.ClosureV ps b0 (.Env [] vs)))
    {x : Bool} (hb1 : RunTo O R.program x b0 b) (hb2 : RunTo O R.program false b' b0)
    {tys : List TypeBinding} {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).ctors (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT O cd R L))
    {xs ws : List Value} (hH : Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV xs))
    (hV : VKs (L.sig R).ctors (codesT O R.program cd) ks xs ws (linkCT O cd R L))
    {bs : List Binding} (hbs : bind_all (xs0.map Prod.fst) ws = .Ok bs) :
    ∃ gg, G h = some gg ∧ ((∃ a, gg (.IntV i :: ws) = .Ok a) ↔
      HasVal G O P (.Env tys (append_env bs vars)) (Inox.Bridge.bodyOf q.eq)) := by
  have hrefl := appRefl_link (L := L) (cd := cd) (D := D') hO hD hTW hC
  rw [← hG] at hrefl
  obtain ⟨gg, hgg, hback⟩ := hrefl h ks k hl.kinds hA
  have hxl : xs.length = xs0.length := by
    have := bind_all_length hbs
    rw [← vks_length hV] at this
    simpa using this
  obtain ⟨bs1, hbs1⟩ := bind_all_ok' (ids := param_ids ps) (vs := xs)
    (by rw [Inox.Encoded.param_ids_length, hlen, hxl])
  have hE' := envOk_lamBody hE hl.ctx hl.nodup hH hV hbs1 hbs
  refine ⟨gg, hgg, ⟨fun ⟨a, ha⟩ => ?_, fun hv => ?_⟩⟩
  · obtain ⟨n, v, hv⟩ := hback _ hcd _ (vk_code_of hj hB) xs ws hH hV a ha
    rw [fapplyA] at hv
    split at hv
    · cases hv
    rw [hbs1] at hv
    obtain ⟨k0, hlow, -⟩ := hl.low
    obtain ⟨v, hv, -⟩ := hb1 _ _ _ hv
    obtain ⟨-, r1, -, N, hN⟩ := hsim.low hlow hE' rfl _ _ hv
    exact ⟨N, r1, hN N le_rfl⟩
  · obtain ⟨n, v, hv⟩ := reflB_sound hO hsim hF hF' hrefl 1000 hr hE' rfl hv
    obtain ⟨v, hv, -⟩ := hb2 _ _ _ hv
    have hf : fapply noGraph O R.program (max n 0 + 1) (.ClosureV ps b0 (.Env [] vs)) xs = .Ok v := by
      rw [fapplyA, dite_eq_right (by omega), hbs1]
      exact (feval_mono_all hO (by omega) b0 _).ok hv
    obtain ⟨-, r2, -, gg', hgg', hans⟩ := hsim.app h ks k hl.kinds _ hcd i B hj hB xs ws hH hV _ _ hf
    rw [hgg] at hgg'
    cases hgg'
    exact ⟨r2, hans⟩

end

section
variable {cd : Ty → Value → Int}

/-- **The applications of a closure that applies the code of a lambda fail exactly where its lowered
body does.** -/
theorem failsAs_of_clo {Hs : List Ty → Ty → Id → Prop} [inst : FunTyping] (hinst : inst = mkTyping Hs)
    {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hC : ClassCodes O R.program cd) {D D' : List Data} {S : List Sig}
    {G : Graph} {P : Program} (hG : G = appGraph cd O R L (codesT O R.program cd) D')
    (hsim : LinkSim G O P R.program (L.sig R) (codesT O R.program cd) (CodeTy O R L) (linkCT O cd R L))
    {F F' : Id → Option (List Id × Expr)} (hF : Defines noGraph R.program F)
    (hF' : Defines G P F') {q : LamCode} {h : Id}
    {ps : List Param} {b0 b b' : Expr} {Γ : Id → Option (Expr × LK)} {c : Id} {xs0 : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    (hl : LamLow R L D q h ps b Γ xs0 Ts U ks k) {As : List Ty} {B' : Ty}
    (hpar : (sigOf q.eq).params = (c, .FunctionType As B') :: xs0) (hAs : xs0.map Prod.snd = As)
    (hA : appReflB R L h = true) {cs : List Id}
    (hargs : lamArgsB D (L.sig R).ctors (L.sig R).kinds cs ks (xs0.map Prod.snd) = true)
    (hr : reflB (L.sig R) (appReflB R L) F F' 1000
      (lamBodyCtx Γ (param_ids ps) (xs0.map Prod.fst) ks) b' (Inox.Bridge.bodyOf q.eq) = true)
    (hlen : ps.length = xs0.length)
    {vs : List Binding} {j : Int}
    {B : Value → Prop} (hj : codesAt (linkCT O cd R L) h (codesT O R.program cd) j = some B)
    (hB : B (.ClosureV ps b0 (.Env [] vs))) (hcd : CodeTy O R L h (.ClosureV ps b0 (.Env [] vs)))
    {x : Bool} (hb1 : RunTo O R.program x b0 b) (hb2 : RunTo O R.program false b' b0)
    {tys : List TypeBinding} {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).ctors (codesT O R.program cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT O cd R L)) {M : SmtModel}
    (hEt : q.EnvOk D M tys vars)
    (hval : ∃ f, HasV D f (.FunctionType As B') ∧ trV D f = __smtx_model_eval M q.code)
    {ps0 : List Param} (hcode : __smtx_model_eval M q.code = trV D (mkClo h ps0 j)) :
    q.FailsAs G O P D S M := by
  intro _
  refine ⟨tys, vars, hEt, fun c0 C0 xs s hh => ?_⟩
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  obtain ⟨f, hf, hfc⟩ := hval
  refine ⟨f, hf, hfc, fun ws hws => ?_⟩
  obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := xs.map Prod.fst) (vs := ws)
    (by simpa using hws.length_eq.symm)
  refine ⟨ws, bs, ⟨hws, rfl, hbs⟩, ?_⟩
  obtain ⟨us, hH, hV⟩ := lamArgs_back (Cd := CodeTy O R L) (C := codesT O R.program cd)
    (CT := linkCT O cd R L) hargs
    (List.forall₂_map_right_iff.mpr hws)
  obtain ⟨gg, hgg, hiff⟩ := answer_iff hO hD hTW hC hG hsim hF hF' hl hA hr hlen hj hB hcd hb1 hb2 hE hH hV hbs
  subst hinst
  let _ := mkTyping Hs
  obtain ⟨h', qs, i, rfl, -, hnd, hlen'⟩ := mkTyping_fun hf
  obtain ⟨rfl, rfl⟩ : h' = h ∧ i = j := by
    rw [hcode] at hfc
    have hc : funCode (mkClo h' qs i) = funCode (mkClo h ps0 j) := by
      simp only [mkClo, trV] at hfc
      injection hfc
    exact mkClo_same (funCode_eq_iff.1 hc)
  have hap : (∃ n a, fapply G O P n (mkClo h' qs i) ws = .Ok a) ↔
      ∃ a, gg (.IntV i :: ws) = .Ok a := by
    have hlen'' : (param_ids qs).length = ws.length := hlen'.trans (by
      rw [← hAs, List.length_map, hws.length_eq])
    refine ⟨fun ⟨n, a, ha⟩ => ⟨a, ?_⟩, fun ⟨a, ha⟩ => ⟨2, a, ?_⟩⟩
    · rwa [fapply_mkClo hgg hnd i hlen'' (fapply_mkClo_fuel ha)] at ha
    · rwa [fapply_mkClo hgg hnd i hlen'' (by omega)]
  have := not_congr (hap.trans hiff)
  unfold Fails
  simpa only [HasVal, not_exists] using this

end

end Inox.Joined
