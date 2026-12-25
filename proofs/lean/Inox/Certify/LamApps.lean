/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.LamEta
public import Inox.Certify.LamNest
public import Inox.Joined.LetsSame
public import Inox.Joined.ContractRuns
public import Std.Data.String.ToNat
import all Inox.FEval
import all Inox.Rules.LamCheck
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Lambdas that apply the function values that they capture to other captured values

A lambda whose body has the application `f(y)` of a function value that it captures to values that it captures, such as
`fun x => g(1)(x)`, has the results of the lambda that captures the value of the application instead, where the application has
one: in the query, where evaluation goes through its term. The two lambdas then have one code (`LamSrc.Coded.capture`), so that
what is known of the second one, for instance that it only applies the value of `g(1)`, holds of the first one.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Logos
open Inox Inox.Bridge Inox.Joined Inox.Lowered Inox.Rules Inox.Model Inox.Semantics
open Inox.Extend Inox.Fresh

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

variable [ByResults]

/-- The lambda `s` with the body `b`, which captures the value of the term `tm` of the type `ty` as the variable `z`, of the
kind `k`, and the variables of `s` that `b` reads. -/
def LamSrc.capturing (s : LamSrc) (z : Id) (k : LK) (ty : Ty) (tm : SmtTerm) (b : Expr) : LamSrc where
  clo := s.clo
  ps := s.ps
  b := b
  h := s.h
  kd x := if x == z then k else s.kd x
  caps := ⟨z, z, ty, tm⟩ :: s.caps.filter fun p => !(p.src == z) && occurs_free p.src (.Lambda s.ps b)
  qry x := !(x == z) && s.qry x

/-- The types of the variables that the body of `s` reads. -/
def capCtx (R : InputRead) (L : Link) (s : LamSrc) : List (Id × Ty) :=
  s.caps.filterMap fun p => (capKTy R L (s.kd p.src)).map (p.src, ·)

/-- The body `c` of the lambda `s` is the template `e0` with the term `t` in the place of the variable `h`, in the lambdas of
the body too, and the lambda `s'` has the one with the variable `z`, of the type `T`, there. -/
def captureOk (R : InputRead) (L : Link) (s s' : LamSrc) (h z : Id) (T : Ty) (t e0 : Expr) (Ts : List Ty) (U : Ty)
    (c : Expr) : Bool :=
  s.okB && s'.okB && s'.typedB R L Ts U && resOkB R U && !(s.caps.any fun p => p.src == z) && !occurs_free z c &&
  ((fvE t).all fun x => s.caps.any fun p => p.src == x) &&
  nestOk R [(h, t, .Variable z)] 20 ((z, T) :: capCtx R L s) s.ps Ts U e0 c s'.b &&
  lamWfC R (capCtx R L s') (.Lambda s'.ps s'.b) (.FunctionType Ts U)

section
variable [inst : Inox.Bridge.FunTyping]

/-- **The lambda that captures the value of a term of its captured variables has the code of the lambda that computes it.** The
term `t` has in the input a value to which that of `tm` is lowered (`hev`), wherever the captured variables have the values of
the query, and two values with one lowering are of one class (`hinj`). -/
theorem LamSrc.Coded.capture {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hD : Decides O R.program) (hR : ByResults.on → ResultsOk O R.program) {L : Link}
    {D : List Data} {bs : List Binding} {M : SmtModel}
    {s : LamSrc} {u : SmtTerm} (hs : s.Coded R L O D bs M u) {Ts : List Ty} {U : Ty}
    (hT : L.appTy R s.h = some (.FunctionType Ts U))
    {c : Expr} (hc : c ∈ sameBodies R (s.tys R L Ts) (s.facts R L Ts) s.ps s.b)
    {h z : Id} {k : LK} {T ty : Ty} {tm : SmtTerm} {t e0 b : Expr} (hk : capKTy R L k = some T)
    (ht : captureOk R L s (s.capturing z k ty tm b) h z T t e0 Ts U c = true)
    (hev : ∀ w v : LiftCap → Value, (∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
          (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
        HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p)) →
      ∃ r r' N, Has (L.sig R).kinds (CodeTy O R L) k r ∧
        VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k r r' (linkCT O (linkCd O R.program) R L) ∧
        HasV D r' ty ∧ __smtx_model_eval M tm = trV D r' ∧
        ∀ E, (∀ p ∈ s.caps, occurs_free p.src t = true → lookup_var E p.src = .Ok (w p)) →
          eval O R.program true N (.Env [] E) t = .Ok r)
    (hinj : ∀ a a' x x', Has (L.sig R).kinds (CodeTy O R L) k a → Has (L.sig R).kinds (CodeTy O R L) k a' →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a x (linkCT O (linkCd O R.program) R L) →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a' x' (linkCT O (linkCd O R.program) R L) →
      HasV D x ty → HasV D x' ty → trV D x = trV D x' → CSame O R.program (erase T) a a') :
    (s.capturing z k ty tm b).Coded R L O D bs M u := by
  simp only [captureOk, Bool.and_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ok1, ok2⟩, htc⟩, hU⟩, hzs⟩, hzc⟩, hfv⟩, hn⟩, hwf⟩ := ht
  have hU := resOkB_spec hU
  have hwf := lamWfC_spec hwf
  rw [List.all_eq_true] at hfv
  have hzs : ∀ p ∈ s.caps, p.src ≠ z := fun p hp => by
    simpa using List.any_eq_false.mp hzs p hp
  obtain ⟨w, v, j, hv, he, hB⟩ := hs
  let zc : LiftCap := ⟨z, z, ty, tm⟩
  let K (p : LiftCap) : Prop := p.src ≠ z ∧ occurs_free p.src (.Lambda s.ps b) = true
  have hkeep : ∀ p, p ∈ (s.capturing z k ty tm b).caps ↔ p = zc ∨ p ∈ s.caps ∧ K p := by
    intro p
    simp [LamSrc.capturing, zc, K]
  have hkz : (s.capturing z k ty tm b).kd z = k := by simp [LamSrc.capturing]
  have hkn : ∀ x, x ≠ z → (s.capturing z k ty tm b).kd x = s.kd x := fun x hx => by simp [LamSrc.capturing, hx]
  obtain ⟨r, r', N, hr1, hr2, hr3, hr4, -⟩ := hev w v fun p hp => ⟨(hv p hp).1, (hv p hp).2.1, (hv p hp).2.2.1⟩
  classical
  let ext (f : LiftCap → Value) (a : Value) (p : LiftCap) : Value := if p.src = z then a else f p
  have hz : ∀ p, K p → p.src ≠ z := fun p h => h.1
  have hx1 : ∀ f a, ext f a zc = a := fun f a => by simp [ext, zc]
  have hx2 : ∀ f a p, K p → ext f a p = f p := fun f a p h => by simp [ext, h.1]
  refine ⟨ext w r, ext v r', j, fun p hp => ?_, he, fun w' v' hw' => ?_⟩
  · rcases (hkeep p).1 hp with rfl | ⟨hp, hK⟩
    · rw [hx1, hx1]
      refine ⟨?_, hr3, hr4, fun hq => ?_⟩
      · show CapVal _ _ _ _ _ z _ _
        rw [CapVal, hkz]
        exact ⟨hr1, hr2⟩
      · simp [LamSrc.capturing, zc] at hq
    · rw [hx2 _ _ p hK, hx2 _ _ p hK]
      obtain ⟨h1, h2, h3, h4⟩ := hv p hp
      refine ⟨?_, h2, h3, fun hq => h4 ?_⟩
      · rw [CapVal, hkn _ hK.1]
        exact h1
      · simp only [LamSrc.capturing, Bool.and_eq_true] at hq
        exact hq.2
  -- the values of the captured variables of `s`: those of the other lambda, where it captures them
  let ws (p : LiftCap) : Value := if K p then w' p else w p
  let us (p : LiftCap) : Value := if K p then v' p else v p
  have hws : ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
      (linkCT O (linkCd O R.program) R L) s.kd p.src (ws p) (us p) ∧
      (us p = v p ∨ EqTy D p.ty ∧ HasV D (us p) p.ty ∧ trV D (us p) = trV D (v p)) := by
    intro p hp
    by_cases hK : K p
    · have := hw' p ((hkeep p).2 (.inr ⟨hp, hK⟩))
      rw [CapVal, hkn _ hK.1, hx2 _ _ p hK] at this
      simp only [ws, us, ite_eq_left hK]
      exact this
    · simp only [ws, us, ite_eq_right hK]
      exact ⟨(hv p hp).1, .inl trivial⟩
  obtain ⟨hs1, hj⟩ := hB ws us hws
  obtain ⟨q, q', N', hq1, hq2, hq3, hq4, hq5⟩ := hev ws us fun p hp => ⟨(hws p hp).1, by
    rcases (hws p hp).2 with h | ⟨-, h2, h3⟩
    · rw [h]; exact ⟨(hv p hp).2.1, (hv p hp).2.2.1⟩
    · exact ⟨h2, (hv p hp).2.2.1.trans h3.symm⟩⟩
  -- the value of the term and that of the variable are of one class
  have hzm := hw' zc ((hkeep zc).2 (.inl rfl))
  rw [hx1] at hzm
  have hzv : CapVal _ _ _ _ _ z _ _ ∧ _ := hzm
  rw [CapVal, hkz] at hzv
  have hzz : HasV D (v' zc) ty ∧ trV D (v' zc) = trV D r' := by
    rcases hzv.2 with h | ⟨-, h2, h3⟩
    · rw [h]; exact ⟨hr3, rfl⟩
    · exact ⟨h2, h3⟩
  have hqs : CSame O R.program (erase T) q (w' zc) :=
    hinj _ _ _ _ hq1 hzv.1.1 hq2 hzv.1.2 hq3 hzz.1 (by rw [hzz.2, ← hr4, hq4])
  have hdT : erase (L.dTy R s.h) = .FunctionType (erase_all Ts) (erase U) := by
    simp only [Link.dTy, hT, Option.getD_some, erase]
  have hself : TCV O R.program (erase (L.dTy R s.h)) ((s.capturing z k ty tm b).closure w') :=
    (s.capturing z k ty tm b).tcv_of_typed hO hTW ok2 hT htc fun p hp => (hw' p hp).1
  -- the closures of the body with the variable, at the two values
  generalize hE : env_vars (Semantics.capture (.Env [] (s.vars ws)) (.Lambda s.ps s.b)) = E
  have hEl : ∀ p ∈ s.caps, lookup_var E p.src = .Ok (ws p) := fun p hp => by
    rw [← hE]; exact LamSrc.lookup_captured ok1 ws p hp
  let V (a : Value) : List Binding := .Binding z a :: E
  have hVz : ∀ a, lookup_var (V a) z = .Ok a := fun a => by simp [V, lookup_var]
  have hVn : ∀ a x, x ≠ z → lookup_var (V a) x = lookup_var E x := fun a x hx => by simp [V, lookup_var, hx]
  have hlook : ∀ a, ∀ p ∈ s.caps, K p → lookup_var (V a) p.src = .Ok (w' p) := fun a p hp hK => by
    rw [hVn _ _ hK.1, hEl p hp]; simp only [ws, ite_eq_left hK]
  have hbd : ∀ p ∈ capCtx R L (s.capturing z k ty tm b), ∃ a, lookup_var (V q) p.1 = .Ok a := by
    intro p hp
    obtain ⟨p', hp', hp⟩ := List.mem_filterMap.mp hp
    obtain ⟨T', -, rfl⟩ := Option.map_eq_some_iff.mp hp
    rcases (hkeep p').1 hp' with rfl | ⟨hp', hK⟩
    · exact ⟨_, hVz _⟩
    · exact ⟨_, hlook _ p' hp' hK⟩
  have hsame : EnvSame O R.program (capCtx R L (s.capturing z k ty tm b)) (V q) (V (w' zc)) := by
    intro x T' hx
    obtain ⟨p, hp, hx⟩ := List.mem_filterMap.mp (ibVarTy_pair hx)
    obtain ⟨T'', hT'', hx⟩ := Option.map_eq_some_iff.mp hx
    cases hx
    rcases (hkeep p).1 hp with rfl | ⟨hp', hK⟩
    · change capKTy R L ((s.capturing z k ty tm b).kd z) = _ at hT''
      rw [hkz, hk] at hT''
      cases hT''
      exact .inl ⟨_, _, hVz _, hVz _, hqs⟩
    · refine .inl ⟨_, _, hlook _ p hp' hK, hlook _ p hp' hK, .step (cstep_self (self_of_kind hT'' ?_))⟩
      exact (hw' p hp).1.1
  obtain ⟨⟨g1p, g1s⟩, hcode⟩ := lamWf_letsFn (ds := []) hO hTW hR hwf hwf hbd hsame
  obtain ⟨⟨g2p, g2s⟩, -⟩ := lamWf_letsFn (ds := []) hO hTW hR hwf hwf
    (envRel_bound hsame hbd) (vs2 := V (w' zc)) (fun x T hx => (hsame x T hx).imp
      (fun ⟨a, a', _, h2, h3⟩ => ⟨a', a', h2, h2, .trans (.symm h3) h3⟩) fun h => ⟨h.2, h.2⟩)
  rw [letsFn_nil hO, letsFn_nil hO] at hcode
  rw [letsFn_nil hO] at g1p g1s g2p g2s
  have G1 := selfT_of_tcv g1p.2 g1s
  have G2 := selfT_of_tcv g2p.2 g2s
  have mid := chainCodeT_inv hO.toSoundRest (erase_erase _) (erase_erase _) (erase_erase _) hcode G1 G2
  simp only [erase] at G1 G2 mid
  rw [hdT] at hs1 hself
  have hf1 : s.closure ws = .ClosureV s.ps s.b (.Env [] E) := by rw [← hE]; rfl
  have hcs : CSame O R.program (.FunctionType (erase_all Ts) (erase U)) (s.closure ws)
      ((s.capturing z k ty tm b).closure w') := by
    refine .trans ?_ (.trans mid ?_)
    · -- the body with the term, and with the variable that has its value, in its lambdas too
      have hall : ∀ x T', (x, T') ∈ (z, T) :: capCtx R L s →
          ∃ a, lookup_var (V q) x = .Ok a ∧ SelfT O R.program (erase T') a := by
        intro x T' hx
        rcases List.mem_cons.mp hx with he | hx
        · cases he
          exact ⟨q, hVz _, self_of_kind hk hq1⟩
        · obtain ⟨p, hp, hx⟩ := List.mem_filterMap.mp hx
          obtain ⟨T'', hT'', hx⟩ := Option.map_eq_some_iff.mp hx
          cases hx
          exact ⟨_, (hVn _ _ (hzs p hp)).trans (hEl p hp), self_of_kind hT'' (hws p hp).1.1⟩
      have mid1 := nestOk_same (N := N') hO hTW hR hn (V := V q) (fun x T' hx => by
          obtain ⟨a, ha, hs⟩ := hall x T' (ibVarTy_pair hx)
          exact .inl ⟨a, a, ha, ha, .step (cstep_self hs)⟩)
        (fun p hp => by obtain ⟨a, ha, -⟩ := hall p.1 p.2 hp; exact ⟨a, ha⟩)
        fun {W} hW n hn p hp => by
          obtain rfl : p = (h, t, .Variable z) := by simpa using hp
          dsimp only
          have h1 := eval_world hO hD hTW.toAnswered hW (hq5 (V q) fun p hp _ =>
            (hVn _ _ (hzs p hp)).trans (hEl p hp))
          obtain ⟨qa, rfl⟩ := world_answers hW
          rw [eval_up (evalOk_withAnswers hO qa) hn h1, eval, env_vars, hVz]
      refine .trans ?_ mid1
      have m1 := (csame_self mid1).1
      have hG := fun e => stepGt_ext (instsOf_ok (O := O) (R := R) hO hTW) e
      rw [hf1] at hs1 ⊢
      have hctx : ∀ {xs}, TCVL O R.program (erase_all Ts) xs → ∀ bx, bind_all (param_ids s.ps) xs = .Ok bx →
          CtxH O R.program (s.tys R L Ts) (.Env [] (append_env bx E)) := fun hx bx hbx => by
        rw [← hE]; exact LamSrc.ctxH ok1 (fun p hp => (hws p hp).1.1) hx hbx
      have hfac : ∀ {xs}, TCVL O R.program (erase_all Ts) xs → ∀ bx, bind_all (param_ids s.ps) xs = .Ok bx →
          ∀ (As : Asm) (m : Int), ∀ f ∈ s.facts R L Ts, f.Holds (A := As) O R.program m (.Env [] (append_env bx E)) :=
        fun hx bx hbx => by
          rw [← hE]; exact LamSrc.factsH ok1 (fun p hp => (hws p hp).1.1) hx hbx
      have same : ∀ {W : Oracle} {xs : List Value} {n : Int}, apply W R.program true n (.ClosureV s.ps c (.Env [] E)) xs =
          apply W R.program true n (lamVal (V q) (.Lambda s.ps c)) xs := by
        intro W xs n
        simp only [lamVal, Semantics.capture]
        rw [apply, apply]
        split
        · rfl
        · cases hb : bind_all (param_ids s.ps) xs with
          | Ok bx =>
            dsimp only
            rw [eval_captured hb]
            refine Inox.Local.eval_local (fun y hy => ?_) _
            have hyz : y ≠ z := fun e => by rw [e, hzc] at hy; cases hy
            by_cases hyp : y ∈ param_ids s.ps
            · exact Inox.Certify.bind_lookup_mem hb _ _ hyp
            · rw [lookup_bind_not _ hb hyp, lookup_bind_not _ hb hyp, hVn _ _ hyz]
          | _ => rfl
      refine csame_of_ev_results hO hTW hU hs1 m1.1 (fun {W} hW {n xs x} hx hr => ?_) fun {W} hW {n xs x} hx hr => ?_
      · obtain ⟨m, hm⟩ := (apply_sameBodies hO hG hc (hctx hx) (hfac hx) hW x).1 ⟨n, hr⟩
        exact ⟨m, x, same.symm.trans hm, Inox.Equivalent.eqv_refl _⟩
      · obtain ⟨m, hm⟩ := (apply_sameBodies hO hG hc (hctx hx) (hfac hx) hW x).2 ⟨n, same.trans hr⟩
        exact ⟨m, x, hm, Inox.Equivalent.eqv_refl _⟩
    · -- the closure of the lambda reads the same values
      refine csame_of_ev_results hO hTW hU G2 hself (fun w _ _ _ _ hr => ⟨_, apply_equiv hO hTW w ?_ hr⟩)
        fun w _ _ _ _ hr => ⟨_, apply_equiv hO hTW w (Inox.Equivalent.eqv_symm ?_) hr⟩
      all_goals
        refine clo_ev fun y hy => ?_
        rw [Inox.Canon.lookup_sort_trim hy, Inox.Canon.lookup_sort_trim hy]
        have hty := htc
        simp only [LamSrc.typedB, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at hty
        obtain ⟨-, p, hp, rfl⟩ := hty.1.1.1 y (fvE_sound _ hy)
        rw [LamSrc.lookup_vars ok2 w' p hp]
        rcases (hkeep p).1 hp with rfl | ⟨hp', hK⟩
        · rw [show lookup_var (V (w' zc)) zc.src = _ from hVz _]
          exact Inox.Equivalent.eqv_refl _
        · rw [hlook _ p hp' hK]
          exact Inox.Equivalent.eqv_refl _
  rw [← hj]
  change SelfT O R.program (erase (L.dTy R s.h)) _ ∧ chainCodeT O R.program (erase (L.dTy R s.h)) _ = _
  rw [hdT]
  exact ⟨(csame_self hcs).2, (chainCodeT_eq hcs).symm⟩

/-! ## Applications -/

/-- The lowering of the values of the kind `k` to the type `ty` of the query keeps their classes: these are of a scalar type,
codes, or of a first-order type whose equality the lowering keeps. -/
def classKind (R : InputRead) (L : Link) (D : List Data) (k : LK) (ty : Ty) : Bool :=
  match k with
  | .code g => tyBeq ty .IntegerType && !L.jfTy (erase (L.dTy R g))
  | k => (match scalarK ty with
      | some k' => k'.eqB k
      | none => false) ||
    eqLK (L.sig R).eqSorts (L.sig R).clSorts k && eqTyCheck D ty && (kindVTy R L k).any fun T =>
      foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program)) (erase T)

theorem classKind_inj {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] {L : Link} {D : List Data}
    (hD : DataOk D) {Pl : Program} (hPD : ProgData D Pl)
    (hEq : ∀ k, eqLK (L.sig R).eqSorts (L.sig R).clSorts k = true → EqK O R.program Pl (L.sig R).kinds (CodeTy O R L)
      (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) k)
    {k : LK} {T ty : Ty} (hk : capKTy R L k = some T) (h : classKind R L D k ty = true) :
    ∀ a a' x x', Has (L.sig R).kinds (CodeTy O R L) k a → Has (L.sig R).kinds (CodeTy O R L) k a' →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a x (linkCT O (linkCd O R.program) R L) →
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a' x' (linkCT O (linkCd O R.program) R L) →
      HasV D x ty → HasV D x' ty → trV D x = trV D x' → CSame O R.program (erase T) a a' := by
  intro a a' x x' h1 h2 v1 v2 t1 t2 he
  unfold classKind at h
  split at h
  · next g =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨T', hT', hk⟩ := Option.bind_eq_some_iff.mp hk
    rw [Option.ite_none_right_eq_some] at hk
    obtain ⟨-, hk⟩ := hk
    cases hk
    have hg : L.dTy R g = T := by
      simp only [kindVTy, kindVTyOf] at hT'
      simp only [Link.dTy, hT', Option.getD_some]
    have c1 : CodeTy O R L g a := by cases h1; assumption
    have c2 : CodeTy O R L g a' := by cases h2; assumption
    obtain ⟨_, _, _, i, B, _, rfl, hi, hb⟩ := vk_code_clo v1
    obtain ⟨_, _, _, j, B', _, rfl, hj, hb'⟩ := vk_code_clo v2
    have hij : i = j := by simpa [trV] using he
    subst hij
    rw [← hg]
    refine chainCodeT_inv hO.toSoundRest (T := erase (L.dTy R g)) (T' := erase (L.dTy R g)) (erase_erase _) (erase_erase _)
      (erase_erase _) ?_ (codeTy_val c1).selfT (codeTy_val c2).selfT
    subst_vars
    rw [code_chain h.2 hi hb, code_chain h.2 hj hb']
  · rcases Bool.or_eq_true_iff.mp h with h | h
    swap
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨he1, he2⟩, he3⟩ := h
      obtain ⟨T', hT', hk'⟩ := Option.bind_eq_some_iff.mp hk
      rw [Option.ite_none_right_eq_some] at hk'
      obtain ⟨-, hk'⟩ := hk'
      cases hk'
      rw [hT'] at he3
      by_contra hn
      exact neK_of_eqTy hO hD hPD (hEq _ he1) (V := erase T) he3 (eqTy_of_check hD he2) (A := (HasV D · ty)) (fun _ h => h)
        h1 h2 v1 v2 t1 t2 (self_of_kind hk h1).tcv (self_of_kind hk h2).tcv hn he
    split at h
    swap
    · cases h
    next k' hk' =>
    have hkk := LK.eqB_eq _ _ h
    subst hkk
    obtain rfl := scalar_inj hk' hD t1 t2 he
    have hs : selfK k' = true := by
      revert hk'
      cases ty <;> simp only [scalarK, reduceCtorEq, false_implies]
      all_goals try split
      all_goals intro hk
      all_goals cases hk
      all_goals rfl
    obtain rfl := vk_self hs v1
    obtain rfl := vk_self hs v2
    exact .step (cstep_self (self_of_kind hk h1))

/-- The kinds of `ks` are those of `ks'`. -/
def kindsEq : List LK → List LK → Bool
  | [], [] => true
  | k :: ks, k' :: ks' => k.eqB k' && kindsEq ks ks'
  | _, _ => false

omit [ByResults] in
theorem kindsEq_eq : ∀ {ks ks' : List LK}, kindsEq ks ks' = true → ks = ks'
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [kindsEq, Bool.and_eq_true] at h
    rw [LK.eqB_eq _ _ h.1, kindsEq_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

/-- The kind, the type in the query and the term of the application of the function value that `s` captures as `f` to the values
that it captures as `ys`. -/
def LamSrc.appOf (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (s : LamSrc) (f : Id) (ys : List Id) :
    Option (LK × Ty × SmtTerm) :=
  match s.caps.find? (·.src == f), ys.mapM fun y => s.caps.find? (·.src == y) with
  | some pf, some ps => match s.kd pf.src with
    | .code g => match (L.sig R).apps g, S.find? fun sg => decide (sg.name = g) with
      | some (ks, k), some sg =>
        if tysBeq (sg.params.map Prod.snd) (pf.ty :: ps.map LiftCap.ty) && tyBeq pf.ty .IntegerType && !sg.app &&
            kindsEq ks (ps.map fun p => s.kd p.src) && mapFreeArgs D (ps.map LiftCap.ty) then
          some (k, sg.ret, spine (.UConst (nm sg.name) (sg.toDef D).ty) (pf.tm :: ps.map LiftCap.tm)) else none
      | _, _ => none
    | _ => none
  | _, _ => none

omit [ByResults] in
theorem caps_mapM {l : List LiftCap} : ∀ {ys : List Id} {ps : List LiftCap},
    (ys.mapM fun y => l.find? (·.src == y)) = some ps → ys = ps.map LiftCap.src ∧ ∀ p ∈ ps, p ∈ l
  | [], ps, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ h => by cases h⟩
  | y :: ys, ps, h => by
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨p, hp, qs, hq, rfl⟩ := h
    obtain ⟨h1, h2⟩ := caps_mapM hq
    refine ⟨?_, fun q hq => ?_⟩
    · rw [List.map_cons, ← h1, show p.src = y by simpa using List.find?_some hp]
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact List.mem_of_find?_eq_some hp
      · exact h2 q hq

/-- The values of the captured variables `ps` are lowered to what the query applies a function to, where their terms are
the arguments. -/
theorem caps_args {O : Oracle} {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {M : SmtModel} {s : LamSrc}
    {w v : LiftCap → Value}
    (hv : ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
      HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p)) {ps : List LiftCap} (hps : ∀ p ∈ ps, p ∈ s.caps)
    (hpl : mapFreeArgs D (ps.map LiftCap.ty) = true) {as : List Value} (has : List.Forall₂ (HasV D) as (ps.map LiftCap.ty))
    (hus : (ps.map LiftCap.tm).map (__smtx_model_eval M) = as.map (trV D)) :
    Has (L.sig R).kinds (CodeTy O R L) (.tuple (ps.map fun p => s.kd p.src)) (.TupleV (ps.map w)) ∧
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (ps.map fun p => s.kd p.src) (ps.map w) as
        (linkCT O (linkCd O R.program) R L) := by
  have hargs : Has (L.sig R).kinds (CodeTy O R L) (.tuple (ps.map fun p => s.kd p.src)) (.TupleV (ps.map w)) ∧
      VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (ps.map fun p => s.kd p.src) (ps.map w) (ps.map v)
        (linkCT O (linkCd O R.program) R L) := by
    clear * - hv hps
    induction ps with
    | nil => exact ⟨.tupleNil, trivial⟩
    | cons p ps ih =>
      obtain ⟨h1, h2⟩ := ih fun q hq => hps q (.tail _ hq)
      have := (hv p (hps p (.head _))).1
      exact ⟨.tupleCons this.1 h1, by simp only [List.map_cons, VKs]; exact ⟨this.2, h2⟩⟩
  rw [mapFreeArgs, Bool.and_eq_true] at hpl
  refine ⟨hargs.1, vks_of_trVs hD (mapFreeD_spec hpl.1) hpl.2 (by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun p hp => (hv p (hps p hp)).2.1) has ?_ hargs.2⟩
  rw [← hus, List.map_map, List.map_map]
  exact List.map_congr_left fun p hp => ((hv p (hps p hp)).2.2).symm

omit [ByResults] in
/-- The arguments of an application of captured variables have the values of these. -/
theorem eval_caps {O : Oracle} {P : Program} {n : Int} {l : List LiftCap} {w : LiftCap → Value} {ps : List LiftCap}
    (hps : ∀ p ∈ ps, p ∈ l) {E : List Binding} {t : Expr}
    (ht : ∀ p ∈ ps, occurs_free p.src t = true)
    (hE : ∀ p ∈ l, occurs_free p.src t = true → lookup_var E p.src = .Ok (w p)) :
    eval_list O P true n (.Env [] E) ((ps.map LiftCap.src).map .Variable) = .Ok (ps.map w) := by
  refine eval_list_vars ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  exact fun p hp => hE p (hps p hp) (ht p hp)

theorem occurs_free_vars {x : Id} {l : List LiftCap} {p : LiftCap} (hp : p ∈ l) (hx : p.src = x) :
    occurs_free_exprs x ((l.map LiftCap.src).map .Variable) = true :=
  occurs_free_exprs_of (a := .Variable x) (by
    simp only [List.map_map, List.mem_map, Function.comp]
    exact ⟨p, hp, by rw [hx]⟩) (by simp [occurs_free])

/-- **The value of an application of captured variables.** Where the query calls the term of the application, evaluation goes
through the application in the input, and the term has the value to which that of the application is lowered. -/
theorem LamSrc.appOf_val {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {G : Graph} [G.Reads] {Pl : Program}
    {D : List Data} {S : List Sig} (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S Pl)
    (hA : ∀ h ks k, (L.sig R).apps h = some (ks, k) → AppsBoth G O R.program (L.sig R).cmap (L.sig R).kinds
      (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k)
    {M : SmtModel} (hcalls : ∀ m, CallsOk G O Pl D S m M) {s : LamSrc} {f : Id} {ys : List Id} {k : LK} {ty : Ty}
    {tm : SmtTerm} (h : s.appOf R L D S f ys = some (k, ty, tm)) (hc : Called G O Pl D S M tm) {w v : LiftCap → Value}
    (hv : ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
      HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p)) :
    ∃ r r' N, Has (L.sig R).kinds (CodeTy O R L) k r ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k r r' (linkCT O (linkCd O R.program) R L) ∧
      HasV D r' ty ∧ __smtx_model_eval M tm = trV D r' ∧
      ∀ E, (∀ p ∈ s.caps, occurs_free p.src (.Application (.Variable f) (ys.map .Variable)) = true →
          lookup_var E p.src = .Ok (w p)) →
        eval O R.program true N (.Env [] E) (.Application (.Variable f) (ys.map .Variable)) = .Ok r := by
  unfold LamSrc.appOf at h
  split at h
  swap
  · cases h
  next pf ps hpf hps =>
  split at h
  swap
  · cases h
  next g hg =>
  split at h
  swap
  · cases h
  next ks k' sg happ hsg =>
  split at h
  swap
  · cases h
  next hok =>
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hpar, hpt⟩, hap⟩, hks⟩, hpl⟩ := hok
  have hpar := tysBeq_eq _ _ hpar
  have hpt := tyBeq_eq _ _ hpt
  have hks := kindsEq_eq hks
  have hsS := List.mem_of_find?_eq_some hsg
  obtain rfl : sg.name = g := by simpa using List.find?_some hsg
  have hpm := List.mem_of_find?_eq_some hpf
  obtain rfl : pf.src = f := by simpa using List.find?_some hpf
  obtain ⟨rfl, hpsm⟩ := caps_mapM hps
  -- the code of the function value
  obtain ⟨⟨hHas, hVK⟩, hvt, hvm⟩ := hv pf hpm
  rw [hg] at hHas hVK
  have hcd : CodeTy O R L sg.name (w pf) := by cases hHas; assumption
  obtain ⟨_, _, _, j, B, hw, hvj, hj, hb⟩ := vk_code_clo hVK
  rw [← hw] at hb
  -- the call that the query makes
  obtain ⟨s0, hs0, us0, vs0, htm, hus, hvs, n, a, hres⟩ := hc
  have hhd := congrArg smtHead htm
  rw [smtHead_uconst_spine, smtHead_uconst_spine] at hhd
  obtain rfl := sig_eq_of_name hS.nodup hs0 hsS (nm_inj (uconst_inj hhd)).symm
  have har := congrArg smtArgs htm
  rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at har
  subst har
  have hvs' := hvs
  rw [hpar] at hvs
  cases hvs with | @cons v0 _ as _ hv0 hvs =>
  simp only [List.map_cons, List.cons.injEq] at hus
  obtain ⟨hus0, hus⟩ := hus
  -- the code
  obtain rfl : v0 = .IntV j := by
    rw [hpt] at hv0
    have he := hus0.symm.trans hvm
    rw [hvj] at he
    cases v0 <;> simp_all [HasV, trV]
  have hargs := caps_args hS.data hv hpsm hpl hvs hus
  rw [← hks] at hargs
  obtain ⟨gg, hgg, hback, hforw⟩ := hA _ _ _ happ (w pf) hcd j B hj hb _ _ hargs.1 hargs.2
  have hans : s0.prop = false ∧ 0 < n ∧ gg (.IntV j :: as) = .Ok a := by
    rcases hres with ⟨hp, h⟩ | ⟨ha, -⟩
    · have hn : 0 < n := by
        by_contra hn
        rw [fcallA, dite_eq_left_of_eq_true (eq_true (by omega))] at h
        cases h
      rw [fcall_graph hgg (by omega)] at h
      exact ⟨hp, hn, h⟩
    · simp [ha] at hap
  obtain ⟨m, r, hr⟩ := hback _ hans.2.2
  obtain ⟨hHr, r', hVr, hgr⟩ := hforw _ _ hr
  have hres' : SRes G O Pl n s0 (.IntV j :: as) r' :=
    .inl ⟨hans.1, by rw [fcall_graph hgg (by omega)]; exact hgr⟩
  refine ⟨r, r', m, hHr, hVr, sres_hasV hO hty hS hP hsS hvs' hres', ?_, fun E hE => ?_⟩
  · rw [eval_spine _ _ _ rfl, List.map_cons, hus0, hus]
    exact eval_of_sres hcalls hsS hvs' hres'
  · have hf : lookup_var E pf.src = .Ok (w pf) := hE pf hpm (by simp [occurs_free])
    rw [eval, eval, env_vars, hf]
    simp only
    rw [eval_caps hpsm (fun p hp => by simp only [occurs_free, occurs_free_vars hp rfl, Bool.or_true]) hE]
    exact hr

/-- The variables that `es` are. -/
def argIds : List Expr → List Id
  | .Variable y :: es => y :: argIds es
  | _ => []

/-- Where the query calls the function that `f` of the input is lowered to, with values that the arguments are lowered to,
the call of `f` has a value in the input, which it lowers to (`def_call_back`): under partial functions. -/
def CallsBack (O : Oracle) (R : InputRead) (L : Link) (G : Graph) (Pl : Program) : Prop :=
  R.total = false → R.keepStuck = true → L.looseLets = false → R.propAsm = false →
    ∀ {f g : Id} {ks : List LK} {k : LK} {o : Option (List Ty)}, (L.sig R).funs f o = some (g, ks, k) → ∀ {θ : List Ty},
    (∀ θ', o = some θ' → TysAt [] θ θ') → ∀ {ids : List Id}, ids.Nodup → ids.length = ks.length →
    ∀ {vs ws : List Value} {bs : List Binding}, bind_all ids vs = .Ok bs → ids.length = ws.length →
    Has (L.sig R).kinds (CodeTy O R L) (.tuple ks) (.TupleV vs) →
    VKs (L.sig R).cmap (codesT O R.program (linkCd O R.program)) ks vs ws (linkCT O (linkCd O R.program) R L) →
    ∀ {m : Int} {q : Value}, fcall G O Pl m g [] [] ws = .Ok q →
    ∃ n a, eval O R.program true n (.Env [] bs) (.FunctionInvocation f θ (ids.map .Variable)) = .Ok a ∧
      Has (L.sig R).kinds (CodeTy O R L) k a ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k a q (linkCT O (linkCd O R.program) R L)

/-- The kind, the type in the query and the term of the call of the function `f` of the input, of the type arguments `θ`, with
the values that `s` captures as `ys`. -/
def LamSrc.callOf (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (s : LamSrc) (f : Id) (θ : List Ty)
    (ys : List Id) : Option (LK × Ty × SmtTerm) :=
  if !R.total && R.keepStuck && !L.looseLets && !R.propAsm then
    match ys.mapM fun y => s.caps.find? (·.src == y) with
    | some ps => (L.callInsts f).findSome? fun o =>
      match (L.sig R).funs f o with
      | some (g, ks, k) => match S.find? fun sg => decide (sg.name = g) with
        | some sg =>
          if (match o with | some θ' => tysAtB [] θ θ' | none => true) &&
              tysBeq (sg.params.map Prod.snd) (ps.map LiftCap.ty) && !sg.app && kindsEq ks (ps.map fun p => s.kd p.src) &&
              mapFreeArgs D (ps.map LiftCap.ty) then
            some (k, sg.ret, spine (.UConst (nm sg.name) (sg.toDef D).ty) (ps.map LiftCap.tm)) else none
        | none => none
      | none => none
    | none => none
  else none

/-- `LamSrc.appOf_val`, for a call of a function of the input. -/
theorem LamSrc.callOf_val {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link} {G : Graph} [G.Reads] {Pl : Program}
    {D : List Data} {S : List Sig} (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S Pl)
    (hB : CallsBack O R L G Pl) {M : SmtModel} (hcalls : ∀ m, CallsOk G O Pl D S m M) {s : LamSrc} {f : Id} {θ : List Ty}
    {ys : List Id} {k : LK} {ty : Ty} {tm : SmtTerm} (h : s.callOf R L D S f θ ys = some (k, ty, tm))
    (hc : Called G O Pl D S M tm) {w v : LiftCap → Value}
    (hv : ∀ p ∈ s.caps, CapVal (L.sig R) (codesT O R.program (linkCd O R.program)) (CodeTy O R L)
        (linkCT O (linkCd O R.program) R L) s.kd p.src (w p) (v p) ∧
      HasV D (v p) p.ty ∧ __smtx_model_eval M p.tm = trV D (v p)) :
    ∃ r r' N, Has (L.sig R).kinds (CodeTy O R L) k r ∧
      VK (L.sig R).cmap (codesT O R.program (linkCd O R.program)) k r r' (linkCT O (linkCd O R.program) R L) ∧
      HasV D r' ty ∧ __smtx_model_eval M tm = trV D r' ∧
      ∀ E, (∀ p ∈ s.caps, occurs_free p.src (.FunctionInvocation f θ (ys.map .Variable)) = true →
          lookup_var E p.src = .Ok (w p)) →
        eval O R.program true N (.Env [] E) (.FunctionInvocation f θ (ys.map .Variable)) = .Ok r := by
  unfold LamSrc.callOf at h
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hfl, h⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hfl
  split at h
  swap
  · cases h
  next ps hps =>
  obtain ⟨o, -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  next g ks k' hf =>
  split at h
  swap
  · cases h
  next sg hsg =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨hat, hpar⟩, hap⟩, hks⟩, hpl⟩ := hok
  have hpar := tysBeq_eq _ _ hpar
  have hks := kindsEq_eq hks
  have hsS := List.mem_of_find?_eq_some hsg
  obtain rfl : sg.name = g := by simpa using List.find?_some hsg
  obtain ⟨rfl, hpsm⟩ := caps_mapM hps
  obtain ⟨s0, hs0, us0, vs0, htm, hus, hvs, n, a, hres⟩ := hc
  have hhd := congrArg smtHead htm
  rw [smtHead_uconst_spine, smtHead_uconst_spine] at hhd
  obtain rfl := sig_eq_of_name hS.nodup hs0 hsS (nm_inj (uconst_inj hhd)).symm
  have har := congrArg smtArgs htm
  rw [smtArgs_uconst_spine, smtArgs_uconst_spine] at har
  subst har
  have hvs' := hvs
  rw [hpar] at hvs
  have hargs := caps_args hS.data hv hpsm hpl hvs hus
  have hq : fcall G O Pl n s0.name [] [] vs0 = .Ok a := by
    rcases hres with ⟨-, h⟩ | ⟨ha, -⟩
    · exact h
    · simp [ha] at hap
  -- the call with names for the arguments
  let ids := (List.range ps.length).map fun i => "arg!" ++ toString i
  have hnd : ids.Nodup := (List.nodup_range).map fun i j h =>
    Nat.repr_injective (by simpa using h)
  have hl : ids.length = ps.length := by simp [ids]
  have hl2 : vs0.length = ps.length := by simpa using hvs.length_eq
  obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ids) (vs := ps.map w) (by simp [hl])
  obtain ⟨m, r, hr, hHr, hVr⟩ := hB h1 h2 h3 h4 hf (θ := θ) (fun θ' he => by subst he; exact tysAt_of hat) hnd
    (by rw [hl, hks, List.length_map]) hbs (hl.trans hl2.symm) (hks ▸ hargs.1) (hks ▸ hargs.2) hq
  refine ⟨r, a, m, hHr, hVr, sres_hasV hO hty hS hP hsS hvs' hres, ?_, fun E hE => ?_⟩
  · rw [eval_spine _ _ _ rfl, hus]
    exact eval_of_sres hcalls hsS hvs' hres
  · rw [← hr, eval, eval, eval_list_vars (bind_lookups hnd hbs),
      eval_caps hpsm (fun p hp => by simp only [occurs_free, occurs_free_vars hp rfl, Bool.or_true]) hE]
    rfl

/-- The kind, the type in the query and the term of an application or a call of values that `s` captures, where the lowering
of its values keeps their classes. -/
def LamSrc.valOf (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (s : LamSrc) (e : Expr) :
    Option (LK × Ty × SmtTerm) :=
  (match e with
    | .Application (.Variable f) es => if varArgs (argIds es) es then s.appOf R L D S f (argIds es) else none
    | .FunctionInvocation f θ es => if varArgs (argIds es) es then s.callOf R L D S f θ (argIds es) else none
    | _ => none).filter fun p => classKind R L D p.1 p.2.1

end

/-! ## The lambdas that capture the values of the applications of a body -/

/-- What `cutApp` makes of an expression in the body of `s`, `k` lambdas deep. -/
def cutAppAt (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (ok : SmtTerm → Bool) (s : LamSrc) (h : Id) :
    Nat → Expr → StateM (List Hole) (Option Expr)
  | k + 1, .Lambda ps b => do
    if (param_ids ps).any fun x => s.caps.any fun p => p.src == x then return none
    return some (.Lambda ps (← absE (cutAppAt R L D S ok s h k) b))
  | _, e => do
    match ← get with
    | [] =>
      if (s.valOf R L D S e).any fun p => ok p.2.2 then
        set [(⟨h, e, h, .IntegerType⟩ : Hole)]
        return some (.Variable h)
      else return none
    | o :: _ => return if exprEq 1000 e o.t then some (.Variable h) else none

/-- The body `c` with the variable `h` in the place of the first application of captured variables whose term `ok` accepts,
at each position of evaluation that has it, also of the lambdas of the body, and this application. -/
def cutApp (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (ok : SmtTerm → Bool) (s : LamSrc) (h : Id) (c : Expr) :
    Expr × List Hole :=
  (absE (cutAppAt R L D S ok s h 20) c).run []

/-- The lambda `s` that captures the value of the first application of `cutApp` in its body `c` instead, as the `i`th
variable, with the term of this. -/
def LamSrc.capApp (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (ok : SmtTerm → Bool) (Ts : List Ty) (U : Ty)
    (i : Nat) (s : LamSrc) (c : Expr) : Option (SmtTerm × LamSrc) :=
  let h := "call!" ++ toString i
  let z := "value!" ++ toString i
  match cutApp R L D S ok s h c with
  | (e0, o :: _) => match s.valOf R L D S o.t with
    | some (k, ty, tm) =>
      let s' := s.capturing z k ty tm ((absE (cutAppAt R L D S ok s z 20) c).run [o]).1
      if ok tm && (capKTy R L k).any fun T => captureOk R L s s' h z T o.t e0 Ts U c then some (tm, s') else none
    | none => none
  | _ => none

/-- The lambda `s` that captures the values of the applications of its body that `ok` accepts, in at most `n` steps, with
the terms of these. -/
def LamSrc.capApps (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (ok : SmtTerm → Bool) (Ts : List Ty) (U : Ty) :
    Nat → LamSrc → List SmtTerm × LamSrc
  | 0, s => ([], s)
  | n + 1, s => match (s.bodies R L Ts).findSome? (s.capApp R L D S ok Ts U n) with
    | some (t, s') => let r := LamSrc.capApps R L D S ok Ts U n s'; (t :: r.1, r.2)
    | none => ([], s)

/-- The lambdas that capture the values of the terms of the bodies of `s` (`LamSrc.lifts`), of the lambdas in these too
(`LamSrc.nestLifts`). -/
def LamSrc.termLifts (R : InputRead) (L : Link) (s : LamSrc) : List LamSrc :=
  (s.lifts R L ++ s.nestLifts R L).map (·.2)

/-- The lambdas that capture the values of the applications of the bodies of `s`, also after its terms (`LamSrc.termLifts`),
with the terms of these applications. -/
def LamSrc.captured (R : InputRead) (L : Link) (D : List Data) (S : List Sig) (ok : SmtTerm → Bool) (s : LamSrc) :
    List (List SmtTerm × LamSrc) :=
  match L.appTy R s.h with
  | some (.FunctionType Ts U) =>
    if s.okB && !L.jfTy (erase (L.dTy R s.h)) then
      ((s :: s.termLifts R L).map (·.capApps R L D S ok Ts U 100)).filter (!·.1.isEmpty)
    else []
  | _ => []

section
variable [inst : Inox.Bridge.FunTyping]

/-- What `LamSrc.Coded` takes to be kept by the captures: the applications that the terms `ts` are of have values. -/
structure CapHyps (O : Oracle) (R : InputRead) (L : Link) (G : Graph) (Pl : Program) (D : List Data) (S : List Sig)
    (M : SmtModel) : Prop where
  sound : O.Sound
  typing : O.TypingWF R.program
  dec : Decides O R.program
  res : ByResults.on → ResultsOk O R.program
  logos : LogosTyping
  wf : model_wf M
  sigs : SigOk D S
  prog : ProgTy G O D S Pl
  apps : ∀ h ks k, (L.sig R).apps h = some (ks, k) → AppsBoth G O R.program (L.sig R).cmap (L.sig R).kinds
    (codesT O R.program (linkCd O R.program)) (CodeTy O R L) (linkCT O (linkCd O R.program) R L) h ks k
  back : CallsBack O R L G Pl
  eqk : ∀ k, eqLK (L.sig R).eqSorts (L.sig R).clSorts k = true → EqK O R.program Pl (L.sig R).kinds (CodeTy O R L)
    (L.sig R).cmap (codesT O R.program (linkCd O R.program)) (linkCT O (linkCd O R.program) R L) k
  calls : ∀ m, CallsOk G O Pl D S m M

theorem LamSrc.capApp_coded {O : Oracle} {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] {L : Link} {G : Graph}
    [G.Reads] {Pl : Program} {D : List Data} {S : List Sig} {M : SmtModel} (H : CapHyps O R L G Pl D S M)
    {ok : SmtTerm → Bool} {Ts : List Ty} {U : Ty} {i : Nat} {s : LamSrc} (hT : L.appTy R s.h = some (.FunctionType Ts U))
    {bs : List Binding} {u : SmtTerm} (hs : s.Coded R L O D bs M u) {c : Expr} (hc : c ∈ s.bodies R L Ts)
    {q : SmtTerm × LamSrc} (h : s.capApp R L D S ok Ts U i c = some q) (hq : Called G O Pl D S M q.1) :
    q.2.Coded R L O D bs M u ∧ q.2.h = s.h ∧ ok q.1 = true := by
  unfold LamSrc.capApp at h
  dsimp only at h
  split at h
  swap
  · cases h
  split at h
  swap
  · cases h
  next k ty tm hval =>
  rw [Option.ite_none_right_eq_some] at h
  obtain ⟨hok, h⟩ := h
  cases h
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hokt, hcap⟩ := hok
  obtain ⟨T, hk, hcap⟩ := (Option.any_eq_true ..).mp hcap
  obtain ⟨hval, hcl⟩ := Option.filter_eq_some_iff.mp hval
  refine ⟨hs.capture H.sound H.typing H.dec H.res hT hc hk hcap (fun w v hv => ?_)
    (classKind_inj H.sound H.sigs.data H.prog.data H.eqk hk hcl), rfl, hokt⟩
  split at hval
  · next f es he =>
    rw [Option.ite_none_right_eq_some] at hval
    rw [he, varArgs_eq hval.1]
    exact LamSrc.appOf_val H.sound H.logos H.sigs H.prog H.apps H.calls hval.2 hq hv
  · next f θ es he =>
    rw [Option.ite_none_right_eq_some] at hval
    rw [he, varArgs_eq hval.1]
    exact LamSrc.callOf_val H.sound H.logos H.sigs H.prog H.back H.calls hval.2 hq hv
  · cases hval

theorem LamSrc.capApps_coded {O : Oracle} {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] {L : Link} {G : Graph}
    [G.Reads] {Pl : Program} {D : List Data} {S : List Sig} {M : SmtModel} (H : CapHyps O R L G Pl D S M)
    {ok : SmtTerm → Bool} {Ts : List Ty} {U : Ty} {bs : List Binding} {u : SmtTerm} : ∀ (n : Nat) {s : LamSrc},
    L.appTy R s.h = some (.FunctionType Ts U) → s.Coded R L O D bs M u →
      (∀ t ∈ (s.capApps R L D S ok Ts U n).1, Called G O Pl D S M t) →
      (s.capApps R L D S ok Ts U n).2.Coded R L O D bs M u
  | 0, _, _, hs, _ => hs
  | n + 1, s, hT, hs, hq => by
    unfold LamSrc.capApps at hq ⊢
    split at hq
    · next t s' hf =>
      obtain ⟨c, hc, h⟩ := List.exists_of_findSome?_eq_some hf
      obtain ⟨h1, h2, -⟩ := LamSrc.capApp_coded H hT hs hc h (hq _ (.head _))
      exact LamSrc.capApps_coded H n (h2 ▸ hT) h1 fun t ht => hq t (.tail _ ht)
    · exact hs

theorem LamSrc.termLifts_coded {O : Oracle} (hO : O.Sound) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    (hTW : O.TypingWF R.program) (hR : ByResults.on → ResultsOk O R.program) {L : Link} {D : List Data} (hD : DataOk D)
    (hty : LogosTyping) {bs : List Binding} {M : SmtModel} (hw : model_wf M) {s : LamSrc} {u : SmtTerm}
    (hs : s.Coded R L O D bs M u) {s' : LamSrc} (h : s' ∈ s.termLifts R L) : s'.Coded R L O D bs M u ∧ s'.h = s.h := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  rcases List.mem_append.mp hp with hp | hp
  · refine ⟨LamSrc.lifts_coded hO hTW hD hty hw hs hp, ?_⟩
    unfold LamSrc.lifts at hp
    split at hp
    swap
    · cases hp
    split at hp
    swap
    · cases hp
    obtain ⟨c, -, hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    swap
    · cases hp
    cases hp
    rfl
  · refine ⟨hs.nestLifts hO hTW hR hD hty hw hp, ?_⟩
    unfold LamSrc.nestLifts at hp
    split at hp
    swap
    · cases hp
    obtain ⟨c, -, hp⟩ := List.mem_filterMap.mp hp
    dsimp only at hp
    split at hp
    · cases hp
    split at hp
    swap
    · cases hp
    cases hp
    rfl

/-- **The lambdas that capture the values of the applications have the code of the lambda**, where evaluation goes through
these applications. -/
theorem LamSrc.captured_coded {O : Oracle} {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R]
    {L : Link} {G : Graph} [G.Reads] {Pl : Program} {D : List Data} {S : List Sig} {M : SmtModel}
    (H : CapHyps O R L G Pl D S M) {ok : SmtTerm → Bool} {bs : List Binding} {u : SmtTerm} {s : LamSrc}
    (hs : s.Coded R L O D bs M u) {q : List SmtTerm × LamSrc} (hq : q ∈ s.captured R L D S ok)
    (hc : ∀ t ∈ q.1, Called G O Pl D S M t) : q.2.Coded R L O D bs M u := by
  unfold LamSrc.captured at hq
  split at hq
  swap
  · cases hq
  next Ts U hT =>
  split at hq
  swap
  · cases hq
  obtain ⟨s0, h0, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
  rcases List.mem_cons.mp h0 with rfl | h0
  · exact LamSrc.capApps_coded H 100 hT hs hc
  · have h := LamSrc.termLifts_coded H.sound H.typing H.res H.sigs.data H.logos H.wf hs h0
    exact LamSrc.capApps_coded H 100 (h.2 ▸ hT) h.1 hc

end

/-! ## The clauses of the query -/

/-- The lambda that `n` names with those that capture the values of its applications, where the link accepts it. -/
def refCaps (R : InputRead) (r : TermSteps) (L : Link) (ok : SmtTerm → Bool) (n : LamRef) : List (List SmtTerm × LamSrc) :=
  match letSrc? R L (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) n with
  | some s => if srcOk2 R r L n && (s.okB && !L.jfTy (erase (L.dTy R s.h))) then
      ([], s) :: ((s.termLifts R L).map fun s => ([], s)) ++ s.captured R L (dataOf r) (sigsR r) ok else []
  | none => []

/-- The conditions of the calls `J` under which evaluation goes through all of the terms `ts`: one for each. -/
def callGuards (J : List (SmtTerm × SmtTerm)) : List SmtTerm → List (List SmtTerm)
  | [] => [[]]
  | t :: ts =>
    let gs := ((J.filter fun q => decide (q.2 = t)).map Prod.fst).eraseDups
    let gs := if gs.contains (.Boolean true) then [.Boolean true] else gs
    gs.flatMap fun g => (callGuards J ts).map (g :: ·)

/-- The equalities of the lambdas `ns1` with the function values that they only apply, and with the lambdas `ns2`, where
one captures the values of applications (`LamSrc.captured`): evaluation goes through these, by the calls `J`. -/
def capClauses (R : InputRead) (r : TermSteps) (L : Link) (J : List (SmtTerm × SmtTerm)) (ns1 ns2 : List (LamName LamRef)) :
    List SmtTerm :=
  let ok := (J.map Prod.snd).contains
  let imp (gs : List SmtTerm) (c : SmtTerm) := impAll (gs.filter (· ≠ .Boolean true)) c
  let l1 := ns1.map fun n => (n, refCaps R r L ok n.ref)
  let l2 := ns2.map fun n => (n, refCaps R r L ok n.ref)
  ((l1.flatMap fun (n, l) => l.flatMap fun (ts, s) => if ts.isEmpty then [] else
      (s.etas R L).flatMap fun t => (callGuards J ts).map fun gs => imp (n.guard :: gs) (.eq n.code t)) ++
    l1.flatMap fun (n1, l1) => l2.flatMap fun (n2, l2) => if n1.code = n2.code then [] else
      l1.flatMap fun (ts1, s1) => l2.flatMap fun (ts2, s2) => if ts1.isEmpty && ts2.isEmpty then [] else
        (srcPairs R L (dataOf r) (LamSrc.bodies R L) s1 s2).flatMap fun ps =>
          (callGuards J (ts1 ++ ts2)).flatMap fun gs =>
            let gs := n1.guard :: n2.guard :: gs ++ (ps.filter fun t => t.1 ≠ t.2).map fun t => .eq t.1 t.2
            [imp gs (.eq n1.code n2.code), imp gs (.eq n2.code n1.code)]).eraseDups.filter
    fun c => decide (__smtx_typeof c = .Bool)

/-- The lambdas `ns`, where they capture the values of applications that `P` holds of, have the codes of the function values
that they only apply, and are equal where the terms that they capture are. -/
def CapsEq (R : InputRead) (r : TermSteps) (L : Link) (ns : List (LamName LamRef)) (P : SmtTerm → Prop) (M : SmtModel) :
    Prop :=
  ∀ ok, ∀ n1 ∈ ns, __smtx_model_eval M n1.guard = SmtValue.Boolean true →
    ∀ q1 ∈ refCaps R r L ok n1.ref, (∀ t ∈ q1.1, P t) →
      (∀ t ∈ q1.2.etas R L, __smtx_model_eval M n1.code = __smtx_model_eval M t) ∧
      ∀ n2 ∈ ns, __smtx_model_eval M n2.guard = SmtValue.Boolean true →
        ∀ q2 ∈ refCaps R r L ok n2.ref, (∀ t ∈ q2.1, P t) →
          ∀ ts ∈ srcPairs R L (dataOf r) (LamSrc.bodies R L) q1.2 q2.2,
            (∀ t ∈ ts, (∀ r, __smtx_model_eval M t.2 ≠ .RegLan r) → __smtx_model_eval M t.1 = __smtx_model_eval M t.2) →
              __smtx_model_eval M n1.code = __smtx_model_eval M n2.code

omit [ByResults] in
theorem callGuards_mem {J : List (SmtTerm × SmtTerm)} {Q : SmtTerm → Prop} {P : SmtTerm → Prop}
    (hJ : ∀ q ∈ J, Q q.1 → P q.2) : ∀ {ts gs : List SmtTerm}, gs ∈ callGuards J ts → (∀ g ∈ gs, Q g) → ∀ t ∈ ts, P t
  | t :: ts, gs, h, hg, t', ht => by
    simp only [callGuards, List.mem_flatMap, List.mem_map] at h
    obtain ⟨g, hm, gs, hgs, rfl⟩ := h
    rcases List.mem_cons.mp ht with rfl | ht
    · have hm : g ∈ ((J.filter fun q => decide (q.2 = t')).map Prod.fst).eraseDups := by
        split at hm
        · next h => rw [List.mem_singleton.mp hm]; simpa using h
        · exact hm
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hm)
      obtain ⟨hq, he⟩ := List.mem_filter.mp hq
      exact of_decide_eq_true he ▸ hJ q hq (hg _ (.head _))
    · exact callGuards_mem hJ hgs (fun g h => hg g (.tail _ h)) _ ht

theorem capClauses_hold (hty : LogosTyping) {R : InputRead} {r : TermSteps} {L : Link} {M : SmtModel} (hw : model_wf M)
    {J : List (SmtTerm × SmtTerm)} {ns ns1 ns2 : List (LamName LamRef)} {P : SmtTerm → Prop} (h : CapsEq R r L ns P M)
    (hJ : ∀ q ∈ J, __smtx_model_eval M q.1 = SmtValue.Boolean true → P q.2) (h1 : ∀ n ∈ ns1, n ∈ ns) (h2 : ∀ n ∈ ns2, n ∈ ns) :
    ∀ c ∈ capClauses R r L J ns1 ns2, __smtx_model_eval M c = SmtValue.Boolean true := by
  intro c hc
  have himp : ∀ {gs : List SmtTerm} {c : SmtTerm}, __smtx_typeof (impAll (gs.filter (· ≠ .Boolean true)) c) = .Bool →
      ((∀ g ∈ gs, __smtx_model_eval M g = SmtValue.Boolean true) → __smtx_model_eval M c = SmtValue.Boolean true) →
      __smtx_model_eval M (impAll (gs.filter (· ≠ .Boolean true)) c) = SmtValue.Boolean true := fun hb h =>
    eval_impAll hty hw hb fun hg => h fun g hm => by
      by_cases he : g = .Boolean true
      · rw [he]; simp [__smtx_model_eval]
      · exact hg g (List.mem_filter.mpr ⟨hm, by simpa using he⟩)
  obtain ⟨hc, hb⟩ := List.mem_filter.mp hc
  have hb := of_decide_eq_true hb
  rcases List.mem_append.mp (List.mem_eraseDups.mp hc) with hc | hc
  · obtain ⟨_, hm, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
    obtain ⟨⟨ts, s⟩, hs, hc⟩ := List.mem_flatMap.mp hc
    dsimp only at hc
    split at hc
    · cases hc
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨gs, hgs, rfl⟩ := List.mem_map.mp hc
    refine himp hb fun hg => eval_eq_of_eq ((h _ n (h1 n hn) (hg _ (.head _)) _ hs ?_).1 t ht)
    exact callGuards_mem hJ hgs fun g h => hg g (.tail _ h)
  · obtain ⟨_, hm1, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨n1, hn1, rfl⟩ := List.mem_map.mp hm1
    obtain ⟨_, hm2, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨n2, hn2, rfl⟩ := List.mem_map.mp hm2
    dsimp only at hc
    split at hc
    · cases hc
    obtain ⟨⟨ts1, s1⟩, hs1, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨⟨ts2, s2⟩, hs2, hc⟩ := List.mem_flatMap.mp hc
    dsimp only at hc
    split at hc
    · cases hc
    obtain ⟨ps, hps, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨gs, hgs, hc⟩ := List.mem_flatMap.mp hc
    have key : (∀ g ∈ n1.guard :: n2.guard :: gs ++ (ps.filter fun t => t.1 ≠ t.2).map fun t => SmtTerm.eq t.1 t.2,
        __smtx_model_eval M g = SmtValue.Boolean true) → __smtx_model_eval M n1.code = __smtx_model_eval M n2.code := by
      intro hg
      have hP := callGuards_mem hJ hgs fun g h => hg g (List.mem_append_left _ (.tail _ (.tail _ h)))
      refine (h _ n1 (h1 n1 hn1) (hg _ (.head _)) _ hs1 fun t ht => hP t (List.mem_append_left _ ht)).2 n2 (h2 n2 hn2)
        (hg _ (.tail _ (.head _))) _ hs2 (fun t ht => hP t (List.mem_append_right _ ht)) ps hps fun t ht hr => ?_
      by_cases he : t.1 = t.2
      · rw [he]
      · exact eval_eq_true_eq
          (hg _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨ht, by simpa using he⟩)))) hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact himp hb fun hg => eval_eq_of_eq (key hg)
    · exact himp hb fun hg => eval_eq_of_eq (key hg).symm

theorem termLifts_interps (R : InputRead) (is : List Interpretation) (L : Link) (s : LamSrc) :
    s.termLifts { R with interps := is } L = s.termLifts R L := by
  simp only [LamSrc.termLifts, lifts_interps, nestLifts_interps]

theorem captured_interps (R : InputRead) (is : List Interpretation) (L : Link) (D : List Data) (S : List Sig)
    (ok : SmtTerm → Bool) : LamSrc.captured { R with interps := is } L D S ok = LamSrc.captured R L D S ok := by
  have hc : cutAppAt { R with interps := is } L D S ok = cutAppAt R L D S ok := by
    funext s h k
    induction k with
    | zero => funext e; cases e <;> rfl
    | succ k ih =>
      funext e
      cases e <;> first | rfl | (simp only [cutAppAt, ih])
  have h0 : ∀ Ts U, LamSrc.capApp { R with interps := is } L D S ok Ts U = LamSrc.capApp R L D S ok Ts U := by
    intro Ts U
    funext i s c
    simp only [LamSrc.capApp, cutApp, hc]
    rfl
  have h : ∀ Ts U n s, LamSrc.capApps { R with interps := is } L D S ok Ts U n s = LamSrc.capApps R L D S ok Ts U n s := by
    intro Ts U n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      simp only [LamSrc.capApps, bodies_interps, ih, h0]
  funext s
  simp only [LamSrc.captured, termLifts_interps, h]
  rfl

theorem capClauses_interps (R : InputRead) (is : List Interpretation) (r : TermSteps) (L : Link) :
    capClauses { R with interps := is } r L = capClauses R r L := by
  have h : refCaps { R with interps := is } r L = refCaps R r L := by
    funext ok n
    have h1 : letSrc? { R with interps := is } L = letSrc? R L := by funext D Γ n; cases n <;> rfl
    simp only [refCaps, h1, srcOk2, srcOkB_interps, withRefs_interps, captured_interps, termLifts_interps]
    rfl
  have h2 : ∀ s : LamSrc, s.etas { R with interps := is } L = s.etas R L := fun s => by
    simp only [LamSrc.etas, bodies_interps]
    rfl
  funext J ns1 ns2
  simp only [capClauses, h, h2, bodies_interps, srcPairs_interps]

theorem captured_congr {R : InputRead} {L L' : Link} (h1 : (L'.sig R).kinds = (L.sig R).kinds)
    (h2 : L'.κ = L.κ) (h3 : L'.instTargs R = L.instTargs R) (h4 : kindVTy R L' = kindVTy R L)
    (h5 : L'.appTy R = L.appTy R) (h6 : L'.jfTy = L.jfTy) (h7 : L'.dTy R = L.dTy R)
    (ha : (L'.sig R).apps = (L.sig R).apps) (he : (L'.sig R).eqSorts = (L.sig R).eqSorts)
    (hq : (L'.sig R).clSorts = (L.sig R).clSorts) (hu : (L'.sig R).funs = (L.sig R).funs)
    (hi : L'.callInsts = L.callInsts) (hoo : L'.looseLets = L.looseLets) :
    LamSrc.bodies R L' = LamSrc.bodies R L ∧ LamSrc.termLifts R L' = LamSrc.termLifts R L ∧
      LamSrc.captured R L' = LamSrc.captured R L := by
  have hf : ∀ s : LamSrc, s.facts R L' = s.facts R L := fun s => by
    funext Ts
    simp only [LamSrc.facts, LamSrc.tys, h4, kindClass_congr h1 h2 h3]
  have hb : LamSrc.bodies R L' = LamSrc.bodies R L := by
    funext s Ts
    simp only [LamSrc.bodies, hf, LamSrc.tys, h4]
  have hc : ∀ s Ts U, LamSrc.typedB s R L' Ts U = LamSrc.typedB s R L Ts U := fun s Ts U => by
    simp only [LamSrc.typedB, LamSrc.ctx, h4]
  have ho : ∀ t s Ts U c, Template.ok t R L' s Ts U c = Template.ok t R L s Ts U c := fun t s Ts U c => by
    simp only [Template.ok, hc]
  have hl : LamSrc.termLifts R L' = LamSrc.termLifts R L := by
    funext s
    simp only [LamSrc.termLifts, LamSrc.lifts, hb, h5, ho, nestLifts_congr h1 h2 h3 h4 h5]
  have hk : capKTy R L' = capKTy R L := by
    funext k
    simp only [capKTy, h4]
  have hK : classKind R L' = classKind R L := by
    funext D k ty
    simp only [classKind, h4, h6, h7, he, hq]
  have hap : ∀ D S s, LamSrc.appOf R L' D S s = LamSrc.appOf R L D S s := fun D S s => by
    funext f ys
    simp only [LamSrc.appOf, ha]
  have hcl : ∀ D S s, LamSrc.callOf R L' D S s = LamSrc.callOf R L D S s := fun D S s => by
    funext f θ ys
    simp only [LamSrc.callOf, hu, hi, hoo]
  have hvl : ∀ D S s, LamSrc.valOf R L' D S s = LamSrc.valOf R L D S s := fun D S s => by
    funext e
    simp only [LamSrc.valOf, hap, hcl, hK]
  have hO : captureOk R L' = captureOk R L := by
    funext s s' h z T t e0 Ts U c
    simp only [captureOk, hc, capCtx, hk]
  have hA : ∀ D S ok Ts U n s, LamSrc.capApps R L' D S ok Ts U n s = LamSrc.capApps R L D S ok Ts U n s := by
    intro D S ok Ts U n
    have hcut : cutAppAt R L' D S ok = cutAppAt R L D S ok := by
      funext s h k
      induction k with
      | zero => funext e; cases e <;> simp only [cutAppAt, hvl]
      | succ k ih => funext e; cases e <;> simp only [cutAppAt, hvl, ih]
    have h0 : LamSrc.capApp R L' D S ok Ts U = LamSrc.capApp R L D S ok Ts U := by
      funext i s c
      simp only [LamSrc.capApp, cutApp, hcut, hvl, hk, hO]
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      simp only [LamSrc.capApps, hb, h0, ih]
  refine ⟨hb, hl, ?_⟩
  funext D S ok s
  simp only [LamSrc.captured, h5, h6, h7, hl, hA]

/-- **The lambdas that the query names, where they capture the values of applications that evaluation goes through, have the
codes of the function values that they only apply, and are equal where what they capture is**, in the models that agree with
the graph of the link. -/
theorem lamNames_caps [inst : Inox.Bridge.FunTyping] {O : Oracle} (hO : O.Sound)
    (hRsp : O.Respects) {R : InputRead} [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program)
    (hR : ByResults.on → ResultsOk O R.program) {r : TermSteps} {L0 L : Link}
    {G : Graph} [G.Reads] [G.Unfolds] {vs : List Value} (hL : LamsLinked O R r L0 L G vs) (hTr : LinkTruth O R r L0 G)
    (hty : LogosTyping) (hS : SigOk (dataOf r) (sigsR r))
    (hP : ProgTy G O (dataOf r) (sigsR r) (linkProgram R r L0)) {bs : List Binding}
    (hbs : bind_all ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.fst) vs =
      .Ok bs)
    (hEnv : EnvTy (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs)) {M : SmtModel} (hw : model_wf M)
    (hcalls : ∀ m, CallsOk G O (linkProgram R r L0) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
      (.Env [] bs) M) (C : List SmtTerm) :
    CapsEq R r L0 (lamNamesOf R r L0 C) (Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M) M := by
  have hB : CallsBack O R L G (linkProgram R r L0) := by
    have h : CallsBack O R L0 G (linkProgram R r L0) := fun htot hks hll hpa {_ _ _ _ _} hf {_} hθ {_} hnd hl {_ _ _} hbs hl2
      hvs hvks {_ _} hq => def_call_back hO hRsp hTW hTr htot hks hll (assumesQD_of htot hks hpa) hf hθ hnd hl hbs hl2 hvs hvks hq
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact h
  have H : CapHyps O R L G (linkProgram R r L0) (dataOf r) (sigsR r) M :=
    ⟨hO, hTW, decides hO hRsp hTW.toAnswered _, hR, hty, hw, hS, hP, hL.apps, hB, hL.sim.eqk, hcalls⟩
  obtain ⟨hB, hLi, hC⟩ : LamSrc.bodies R L = LamSrc.bodies R L0 ∧ LamSrc.termLifts R L = LamSrc.termLifts R L0 ∧
      LamSrc.captured R L = LamSrc.captured R L0 := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> refine captured_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
  obtain ⟨hAT, hJF, hDT, hLS⟩ : L.appTy R = L0.appTy R ∧ L.jfTy = L0.jfTy ∧ L.dTy R = L0.dTy R ∧
      ∀ Γ n, letSrc? R L (dataOf r) Γ n = letSrc? R L0 (dataOf r) Γ n := by
    obtain ⟨_, rfl | rfl⟩ := hL.link <;> exact ⟨rfl, rfl, rfl, fun Γ n => by cases n <;> rfl⟩
  have hE : LamSrc.etas R L0 = LamSrc.etas R L := by
    funext s
    have : s.etaOf R L = s.etaOf R L0 := by
      funext c
      simp only [LamSrc.etaOf, hDT]
    simp only [LamSrc.etas, hB, hAT, hJF, hDT, this]
  have hSP : srcPairs R L0 (dataOf r) = srcPairs R L (dataOf r) := by
    funext B s1 s2
    simp only [srcPairs, hAT, hJF, hDT]
  have key : ∀ ok, ∀ n ∈ lamNamesOf R r L0 C, __smtx_model_eval M n.guard = SmtValue.Boolean true →
      ∀ q ∈ refCaps R r L0 ok n.ref, (∀ t ∈ q.1, Called G O (linkProgram R r L0) (dataOf r) (sigsR r) M t) →
        q.2.Coded R L O (dataOf r) bs M n.code := by
    intro ok n hn hg q hq hc
    unfold refCaps at hq
    split at hq
    swap
    · cases hq
    next s hs =>
    split at hq
    swap
    · cases hq
    next hb =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨h2, ok, hj⟩ := hb
    have hc0 := lamNames_coded hO hRsp hTW hL hty hS hP hbs hEnv hw hcalls hV C n hn hg h2 s
      ((hLS _ _).trans hs) ok (by rw [hJF, hDT]; exact hj)
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact hc0
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
        exact (LamSrc.termLifts_coded hO hTW hR hS.data hty hw hc0 (hLi ▸ hp)).1
    · exact LamSrc.captured_coded H hc0 (hC ▸ hq) hc
  intro ok n1 hn1 hg1 q1 hq1 hc1
  have k1 := key ok n1 hn1 hg1 q1 hq1 hc1
  refine ⟨fun t ht => LamSrc.etas_eq hO hTW k1 (hE ▸ ht), fun n2 hn2 hg2 q2 hq2 hc2 ts hts ht => ?_⟩
  rw [hSP, ← hB] at hts
  exact srcPairs_eq hO hTW hS.data k1 (key ok n2 hn2 hg2 q2 hq2 hc2) (fun _ _ _ h => h) hts ht

end Inox.Certify
