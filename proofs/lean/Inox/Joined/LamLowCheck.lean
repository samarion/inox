/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls
import Inox.Joined.LamLow
import Inox.Lowered.LowerSound

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QaFree
open Inox.Simplified (OfTy)
open Inox.Encoded (FunIn)

/-!
## The check of lambdas typed by the lowering of their bodies

`lowBodyOk` checks that a lambda of integer and Boolean parameters, which captures variables of
`Γc` of integer and Boolean types, has a body that reads no answers and is lowered to an integer
or a Boolean in the signature `S` of rank 1 (`rank1`), whose functions it lowers too. Its
closures then have results of that type (`funPlain_lowBody`).
-/

/-- The signature of the bodies of lambdas of rank 1 of the link. -/
def Link.sig1 (L : Link) (R : InputRead) : LSig := rank1 (L.sig R) (qfFuns R.funs)

/-- The functions of the lowered program. -/
def Link.lowFs (L : Link) (R : InputRead) (r : TermSteps) : List FunDef :=
  r.equations.map funOf ++ freeDefs (freeSigs r) (freeBodies R r L)

/-- The functions of `qfFuns` of `S` are lowered, in `S`, to those of `fs`. -/
def rank1FunsOk (fns : List FunDef) (S : LSig) (fs : List FunDef) : Bool :=
  (qfFuns fns).all fun f => match S.funs f with
    | some (g, ks, k) => funCheck S fns fs f g ks k
    | none => true

/-- The body `b` of a lambda of parameters `ps` of the types `Ts`, which captures the variables of
`Γc`, reads no answers and is lowered in `S` to the kind of `U`. -/
def lowBodyOk (fns : List FunDef) (ss : List ADTSort) (S : LSig) (fs : List FunDef) (ps : List Param) (b : Expr)
    (Ts : List Ty) (U : Ty) (Γc : List (Id × Ty)) : Bool :=
  qfOk (qfFuns fns) (.Program fns [] ss [] .NoFunctionEquality .PartialFunctions) &&
    rank1FunsOk fns S fs &&
  qaFree ((qfFuns fns).contains ·) b && Ts.all intOrBool && intOrBool (baseTy U) &&
  Γc.all (fun p => intOrBool p.2) && decide (param_ids ps).Nodup &&
  (param_ids ps).length == Ts.length &&
  match lower S (fun _ _ => none) 1000 [] (lowCtx (param_ids ps) (Ts.map ibK) Γc) b with
  | some (_, k) => LK.eqB k (ibK (baseTy U))
  | none => false

theorem funs_rank1 {R : InputRead} {S0 : LSig} {fs : List FunDef} {Ps P : Program}
    (hPs : ∀ f tp ps b, lookup_fun R.funs f = .Ok (.FunDef f tp ps b) → FunIn f tp ps b Ps)
    (hP : ∀ g ps b, lookup_fun fs g = .Ok (.FunDef g [] ps b) → FunIn g [] ps b P)
    (h : rank1FunsOk R.funs (rank1 S0 (qfFuns R.funs)) fs = true) :
    Funs Ps P (rank1 S0 (qfFuns R.funs)) := by
  intro f g ks k hf
  have hf' := hf
  simp only [rank1] at hf'
  split at hf'
  · next hc =>
    have h1 := List.all_eq_true.mp h f (by simpa using hc)
    simp only [hf] at h1
    unfold funCheck at h1
    split at h1
    · next f0 tp ps b g1 tp' ps' b' hb hb' =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hnd⟩, hl1⟩, hl2⟩, hl⟩ := h1
      exact ⟨tp, ps, ps', b, b', hPs _ _ _ _ hb, hP _ _ _ hb', hnd, hl1, hl2, funBodyCheck_sound hl⟩
    · cases h1
  · cases hf'

/-- The closures of a lambda of `lowBodyOk` have results of the type of its body. -/
theorem funPlain_lowBody {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {R : InputRead} {S0 : LSig} {G : Graph} {P : Program} {fs : List FunDef}
    (hPs : ∀ f tp ps b, lookup_fun R.funs f = .Ok (.FunDef f tp ps b) → FunIn f tp ps b R.program)
    (hP : ∀ g ps b, lookup_fun fs g = .Ok (.FunDef g [] ps b) → FunIn g [] ps b P)
    (hC : Ctors R.program P S0)
    (hG : ∀ f g ks k, S0.funs f = some (g, ks, k) → G g = none)
    (hInl : ∀ f ps b, S0.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b R.program ∧
      ∀ ts, S0.inlT f = some ts → ts = tparams)
    (hMerge : MapsOk G O P S0) (hPart : partialFns R.program = true → S0.isPartial = true)
    (hS0 : S0.tenv = [])
    {ps : List Param} {b : Expr} {Ts : List Ty} {U : Ty} {Γc : List (Id × Ty)}
    {vs : List Binding}
    (hok : lowBodyOk R.funs R.sorts (rank1 S0 (qfFuns R.funs)) fs ps b Ts U Γc = true)
    (hpe : erase_all (O.resolve_all [] (param_types ps)) = erase_all Ts)
    (hCap : ∀ x T, Γc.lookup x = some T → ∃ w, lookup_var vs x = .Ok w ∧ IBV T w) :
    FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) := by
  simp only [lowBodyOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hqf, hfo⟩, hq⟩, hTs⟩, hU⟩, hΓ⟩, hnd⟩, hlen⟩, hlow⟩ := hok
  split at hlow
  · next b' k hl =>
    cases LK.eqB_eq _ _ hlow
    have hF := funs_rank1 hPs hP hfo
    exact funPlain_lowered (S := rank1 S0 (qfFuns R.funs)) (G := G) (P := P)
      (C := fun _ => none) (Cd := fun _ _ => True) hO (show QaProg _ R.program from qaProg_of_qfOk hqf)
      (fun h B env env' hE hT fuel v hv =>
        eval_rank1 hO hTW hF hC hG hInl hMerge hPart hS0 h B env env' hE hT fuel v hv)
      hpe hTs hU hnd hlen
      (fun x T hx => ⟨hΓ _ (Inox.Lowered.mem_of_lookup hx), hCap x T hx⟩) hq
      (lower_lowers _ hl)
  · cases hlow

theorem lookup_map_const {α : Type} {T0 T : Ty} {x : Id} :
    ∀ {as : List (Id × α)}, (as.map fun p => (p.1, T0)).lookup x = some T →
      T = T0 ∧ ∃ p ∈ as, p.1 = x
  | [], h => by simp at h
  | p :: as, h => by
    simp only [List.map_cons, List.lookup_cons] at h
    by_cases hx : x = p.1
    · rw [show (x == p.1) = true from by simpa using hx] at h
      cases h
      exact ⟨rfl, p, List.mem_cons_self, hx.symm⟩
    · rw [show (x == p.1) = false from by simpa using hx] at h
      obtain ⟨h1, q, hq, h2⟩ := lookup_map_const h
      exact ⟨h1, q, List.mem_cons_of_mem _ hq, h2⟩

theorem lowBodyOk_caps {fns : List FunDef} {ss : List ADTSort} {S : LSig} {fs : List FunDef} {ps : List Param} {b : Expr}
    {Ts : List Ty} {U : Ty} {Γc : List (Id × Ty)} (h : lowBodyOk fns ss S fs ps b Ts U Γc = true) :
    ∀ q ∈ Γc, intOrBool q.2 = true := by
  simp only [lowBodyOk, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.1.1.2

end Inox.Joined
