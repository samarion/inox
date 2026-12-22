/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Hopeful
import Inox.Joined.Read

/-!
# The typing of functions that relate

Two programs `Ps` and `P`, such as an input and what the encoders make of it, may give functions
that do the same on arguments that relate (`ApplyAlike`). This module shows that where the
function of `Ps` is of a type of functions, that of `P` is of the type that corresponds to it
(`fn_typed`), and that the functions of both types correspond (`fn_alike`) where `P` admits only
functions that relate to a function of the type in `Ps`.

The typing of a type of `P` is determined for every value (`Alike.wf`), as a function that isn't
admitted is of no type. That of `Ps` need not be: its functions may assume propositions that
nothing determines, and then neither are nor aren't of a type. The function of `P` is of its type
only where that of `Ps` is determined to be.
-/

namespace Inox.FnTyping
open Inox.Semantics Inox.Joined

variable {O : Oracle} {Ps P : Program}

/-- The values of the type `t` of `Ps` in the environment `env` correspond to those of the type
`t'` of `P` in `env'`, by the relation `R`. -/
structure Alike (O : Oracle) (Ps P : Program) (R : Value → Value → Prop) (env env' : Env)
    (t t' : Ty) : Prop where
  /-- The typing of `P` is determined. -/
  wf : ∀ v', O.WFC (.has_type P env' v' t')
  /-- A value has the type where one that it relates to has. -/
  pair : ∀ v v', R v v' → O.has_type Ps env v t = true → O.has_type P env' v' t' = true
  fwd : ∀ v, O.has_type Ps env v t = true → ∃ v', R v v'
  back : ∀ v', O.has_type P env' v' t' = true → ∃ v, O.has_type Ps env v t = true ∧ R v v'

/-- `Alike` for lists of values and types. -/
structure AlikeL (O : Oracle) (Ps P : Program) (R : List Value → List Value → Prop)
    (env env' : Env) (ts ts' : List Ty) : Prop where
  wf : ∀ vs', O.WFC (.have_types P env' vs' ts')
  pair : ∀ vs vs', R vs vs' → O.have_types Ps env vs ts = true →
    O.have_types P env' vs' ts' = true
  fwd : ∀ vs, O.have_types Ps env vs ts = true → ∃ vs', R vs vs'
  back : ∀ vs', O.have_types P env' vs' ts' = true →
    ∃ vs, O.have_types Ps env vs ts = true ∧ R vs vs'

theorem AlikeL.nil (hO : O.Sound) (hTS : O.TypingWF Ps) (hT : O.TypingWF P)
    {R : List Value → List Value → Prop} {env env' : Env}
    (hR : ∀ vs vs', R vs vs' ↔ vs = [] ∧ vs' = []) :
    AlikeL O Ps P R env env' [] [] := by
  have w : ∀ (Q : Program) (e : Env) vs, O.WFC (.have_types Q e vs []) := fun Q e vs => by
    cases vs <;> wfc_leaf
  have e : ∀ {Q : Program} (_ : O.TypingWF Q) (e : Env) vs,
      O.have_types Q e vs [] = true ↔ vs = [] :=
    fun {Q} hT e vs => by
      rw [(hT.so hO).have_types _ _ _ _ (w Q e vs)]
      cases vs <;> simp
  refine ⟨w P env', fun vs vs' h _ => ?_, fun vs h => ?_, fun vs' h => ?_⟩
  · exact (e hT _ _).2 ((hR _ _).1 h).2
  · exact ⟨[], (hR _ _).2 ⟨(e hTS _ _).1 h, rfl⟩⟩
  · exact ⟨[], (e hTS _ _).2 rfl, (hR _ _).2 ⟨rfl, (e hT _ _).1 h⟩⟩

theorem AlikeL.cons (hO : O.Sound) (hTS : O.TypingWF Ps) (hT : O.TypingWF P)
    {R1 : Value → Value → Prop} {R2 R : List Value → List Value → Prop} {env env' : Env}
    {t t' : Ty} {ts ts' : List Ty} (h1 : Alike O Ps P R1 env env' t t')
    (h2 : AlikeL O Ps P R2 env env' ts ts')
    (hR : ∀ vs vs', R vs vs' ↔
      ∃ u us u' us', vs = u :: us ∧ vs' = u' :: us' ∧ R1 u u' ∧ R2 us us') :
    AlikeL O Ps P R env env' (t :: ts) (t' :: ts') := by
  have iff : ∀ {Q : Program} (_ : O.TypingWF Q) {e : Env} {u : Value} {us : List Value} {t : Ty}
      {ts : List Ty}, O.have_types Q e (u :: us) (t :: ts) = true ↔
        O.has_type Q e u t = true ∧ O.have_types Q e us ts = true := by
    intro Q hT e u us t ts
    constructor
    · intro h
      rw [(hT.so hO).have_types _ _ _ _ (hT.wf (q := .have_types ..) h)] at h
      simpa using h
    · rintro ⟨h1, h2⟩
      refine hT.answer_of_step (q := .have_types ..) fun qa hqa => ?_
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨hqa.2 _ _ (hT.det_has_type hO h1), hqa.2 _ _ (hT.det_have_types hO h2)⟩
  have nil : ∀ {Q : Program} (_ : O.TypingWF Q) {e : Env} {t : Ty} {ts : List Ty},
      O.have_types Q e [] (t :: ts) = true → False := by
    intro Q hT e t ts h
    rw [(hT.so hO).have_types _ _ _ _ (hT.wf (q := .have_types ..) h)] at h
    cases h
  refine ⟨fun vs' => ?_, fun vs vs' h hv => ?_, fun vs hv => ?_, fun vs' hv => ?_⟩
  · cases vs' with
    | nil => wfc_leaf
    | cons u us =>
      obtain ⟨β, hβ⟩ := h1.wf u
      obtain ⟨γ, hγ⟩ := h2.wf us
      exact ⟨β && γ, hT.step fun qa hqa => by
        simp only [Oracle.rhsWith, hqa.2 _ _ hβ, hqa.2 _ _ hγ]⟩
  · obtain ⟨u, us, u', us', rfl, rfl, r1, r2⟩ := (hR _ _).1 h
    have hv := (iff hTS).1 hv
    exact (iff hT).2 ⟨h1.pair _ _ r1 hv.1, h2.pair _ _ r2 hv.2⟩
  · cases vs with
    | nil => exact (nil hTS hv).elim
    | cons u us =>
      have hv := (iff hTS).1 hv
      obtain ⟨u', r1⟩ := h1.fwd u hv.1
      obtain ⟨us', r2⟩ := h2.fwd us hv.2
      exact ⟨_, (hR _ _).2 ⟨_, _, _, _, rfl, rfl, r1, r2⟩⟩
  · cases vs' with
    | nil => exact (nil hT hv).elim
    | cons u us =>
      have hv := (iff hT).1 hv
      obtain ⟨u', g1, r1⟩ := h1.back u hv.1
      obtain ⟨us', g2, r2⟩ := h2.back us hv.2
      exact ⟨_, (iff hTS).2 ⟨g1, g2⟩, (hR _ _).2 ⟨_, _, _, _, rfl, rfl, r1, r2⟩⟩

/-- The functions `f` of `Ps` and `f'` of `P` have values that relate by `RR` at arguments that
relate by `RA`. A value of `f'` under some answers is one of `f` under the most hopeful ones, as an
evaluation that gives a value only reads assumptions that hold. A value of `f` that doesn't depend
on the answers is one of `f'` under any. -/
structure ApplyAlike (O : Oracle) (Ps P : Program) (RA : List Value → List Value → Prop)
    (RR : Value → Value → Prop) (f f' : Value) : Prop where
  fwd : ∀ vs vs', RA vs vs' → ∀ n r, apply_with O O.doubtful Ps true n f vs = .Ok r →
    ∀ qa, O.ConsistentC qa → ∃ m r', apply_with O qa P true m f' vs' = .Ok r' ∧ RR r r'
  back : ∀ vs vs', RA vs vs' → ∀ qa, O.ConsistentC qa → ∀ n r',
    apply_with O qa P true n f' vs' = .Ok r' →
      ∃ m r, apply_with O O.hopeful Ps true m f vs = .Ok r ∧ RR r r'

/-- Both programs have total functions, or both partial ones. -/
def SameFns : Program → Program → Prop
  | .Program _ _ _ _ _ ft, .Program _ _ _ _ _ ft' => ft = ft'

/-- What a type of functions asks of its functions, of a type of `Ps` and one of `P`: the values of
the types without their refinements, and those of the types themselves, correspond. -/
structure FnTys (O : Oracle) (Ps P : Program) (RA : List Value → List Value → Prop)
    (RR : Value → Value → Prop) (env env' : Env) (ts ts' : List Ty) (u u' : Ty) : Prop where
  args0 : AlikeL O Ps P RA (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase_all (O.resolve_all (env_types env) ts)) (erase_all (O.resolve_all (env_types env') ts'))
  res0 : Alike O Ps P RR (.Env [] (env_vars env)) (.Env [] (env_vars env'))
    (erase (O.resolve (env_types env) u)) (erase (O.resolve (env_types env') u'))
  args : AlikeL O Ps P RA env env' ts ts'
  res : Alike O Ps P RR env env' u u'

/-- The values of `f'` are of the types that those of `f` are of. -/
theorem function_typed (hO : O.Sound) (hTS : O.TypingWF Ps) (hT : O.TypingWF P)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} {u u' : Ty} (hF : FnTys O Ps P RA RR env env' ts ts' u u') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f') (h : O.function_has_type Ps env f ts u = true) :
    O.DetC QEquiv.SQ (.function_has_type P env' f' ts' u') true := by
  refine hT.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_true_eq]
  intro vs' n r'
  by_cases happ : apply_with O qa P true n f' vs' = .Ok r'
  · have ans : ∀ {q : Question}, O.WFC q → qa q = O.answer q := fun ⟨β, h⟩ =>
      (hqa.2 _ _ h).trans (hT.detC _ _ h).symm
    simp only [happ, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true']
    rw [ans (hF.args0.wf vs'), ans (hF.res0.wf r'), ans (hF.args.wf vs'), ans (hF.res.wf r')]
    have key : ∀ {b c : Bool}, (b = true → c = true) → b = false ∨ c = true := by
      intro b c h
      cases b
      · exact .inl rfl
      · exact .inr (h rfl)
    refine ⟨key fun hv => ?_, key fun hv => ?_⟩
    · obtain ⟨vs, hvs, hr⟩ := hF.args0.back vs' hv
      obtain ⟨m, r, e, hR⟩ := ha.back _ _ hr qa hqa _ _ happ
      exact hF.res0.pair _ _ hR ((fht_with hO hTS h hTS.hopeful_consistentC e).1 hvs)
    · obtain ⟨vs, hvs, hr⟩ := hF.args.back vs' hv
      obtain ⟨m, r, e, hR⟩ := ha.back _ _ hr qa hqa _ _ happ
      exact hF.res.pair _ _ hR ((fht_with hO hTS h hTS.hopeful_consistentC e).2 hvs)
  · simp [happ]

/-- `f'` has values where `f` has to have some. -/
theorem function_total (hO : O.Sound) (hTS : O.TypingWF Ps) (hT : O.TypingWF P)
    (hs : SameFns Ps P) {RA : List Value → List Value → Prop} {RR : Value → Value → Prop}
    {env env' : Env} {ts ts' : List Ty} (hA : AlikeL O Ps P RA env env' ts ts') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f') (h : O.function_terminates Ps env f ts = true) :
    O.DetC QEquiv.SQ (.function_terminates P env' f' ts') true := by
  have hd : O.DetC QEquiv.SQ (.function_terminates Ps env f ts) true := hTS.det hO h
  refine hT.step fun qa hqa => ?_
  have h0 := hd.rhs hTS.doubtful_consistentC
  obtain ⟨_, _, _, _, _, ft⟩ := Ps
  obtain ⟨fs, cs, ss, is, eq, ft'⟩ := P
  cases (hs : ft = ft')
  cases ft with
  | PartialFunctions => rfl
  | TotalFunctions =>
    simp only [Oracle.rhsWith, decide_eq_true_eq] at h0 ⊢
    intro vs'
    cases hv : qa (.have_types (.Program fs cs ss is eq .TotalFunctions) env' vs' ts') with
    | false => rfl
    | true =>
      have hv : O.have_types (.Program fs cs ss is eq .TotalFunctions) env' vs' ts' = true := by
        obtain ⟨β, hβ⟩ := hA.wf vs'
        have := hqa.2 _ _ hβ
        rw [hv] at this
        exact hT.detC _ _ (this ▸ hβ)
      obtain ⟨vs, hvs, hr⟩ := hA.back vs' hv
      have h1 := h0 vs
      rw [hTS.doubtful_consistentC.2 _ _ (hTS.det_have_types hO hvs)] at h1
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq] at h1
      obtain ⟨n, r, e⟩ := h1
      obtain ⟨m, r', e', _⟩ := ha.fwd _ _ hr n r e qa hqa
      simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq]
      exact ⟨m, r', e'⟩

/-- The types of the parameters of a closure are those of the arguments of a type of functions. -/
def ParamsAre (O : Oracle) (env : Env) (ts : List Ty) : Value → Prop
  | .ClosureV ps _ cenv => erase_all (O.resolve_all (env_types cenv) (param_types ps)) =
      erase_all (O.resolve_all (env_types env) ts)
  | _ => False

/-- A function is of the type that corresponds to one of which a function that it relates to is. -/
theorem fn_typed (hO : O.Sound) (hTS : O.TypingWF Ps) (hT : O.TypingWF P) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} {u u' : Ty} (hF : FnTys O Ps P RA RR env env' ts ts' u u') {f f' : Value}
    (ha : ApplyAlike O Ps P RA RR f f') (hp : ParamsAre O env' ts' f')
    (hadm : admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' = true)
    (h : O.has_type Ps env f (.FunctionType ts u) = true) :
    O.DetC QEquiv.SQ (.has_type P env' f' (.FunctionType ts' u')) true := by
  rw [(hTS.so hO).has_type _ _ _ _ (hTS.wf (q := .has_type ..) h)] at h
  cases f with
  | ClosureV ps b e =>
    cases f' with
    | ClosureV ps' b' e' =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 := function_typed hO hTS hT hF ha h.1.2
      have h2 := function_total hO hTS hT hs hF.args ha h.2.1
      refine hT.step fun qa hqa => ?_
      simp only [Oracle.rhsWith, hqa.2 _ _ h1, hqa.2 _ _ h2, hadm, Bool.and_true, decide_eq_true_eq]
      exact hp
    | _ => exact hp.elim
  | _ => simp at h

/-- The functions of a type of `Ps` and of the type of `P` that corresponds to it correspond, where
`P` admits those that relate to a function of the type of `Ps`, and no others. -/
theorem fn_alike (hO : O.Sound) (hTS : O.TypingWF Ps) (hT : O.TypingWF P) (hs : SameFns Ps P)
    {RA : List Value → List Value → Prop} {RR RF : Value → Value → Prop} {env env' : Env}
    {ts ts' : List Ty} {u u' : Ty} (hF : FnTys O Ps P RA RR env env' ts ts' u u')
    (ha : ∀ f f', RF f f' → O.has_type Ps env f (.FunctionType ts u) = true →
      ApplyAlike O Ps P RA RR f f' ∧ ParamsAre O env' ts' f')
    (hadm : ∀ f', admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' = true ↔
      ∃ f, O.has_type Ps env f (.FunctionType ts u) = true ∧ RF f f')
    (hfwd : ∀ f, O.has_type Ps env f (.FunctionType ts u) = true → ∃ f', RF f f') :
    Alike O Ps P RF env env' (.FunctionType ts u) (.FunctionType ts' u') := by
  have typed : ∀ f f', RF f f' → O.has_type Ps env f (.FunctionType ts u) = true →
      O.DetC QEquiv.SQ (.has_type P env' f' (.FunctionType ts' u')) true := fun f f' hr h =>
    fn_typed hO hTS hT hs hF (ha f f' hr h).1 (ha f f' hr h).2 ((hadm f').2 ⟨f, h, hr⟩) h
  have out : ∀ f', admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' = false →
      O.DetC QEquiv.SQ (.has_type P env' f' (.FunctionType ts' u')) false := fun f' h =>
    hT.step fun qa _ => by
      cases f' <;> simp only [Oracle.rhsWith, h, Bool.and_false]
  refine ⟨fun f' => ?_, fun f f' hr h => hT.detC _ _ (typed f f' hr h), hfwd, fun f' h => ?_⟩
  · cases h : admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' with
    | false => exact ⟨_, out f' h⟩
    | true =>
      obtain ⟨f, h1, h2⟩ := (hadm f').1 h
      exact ⟨_, typed f f' h2 h1⟩
  · cases h' : admitted O P (O.resolve (env_types env') (.FunctionType ts' u')) f' with
    | false =>
      have := hT.detC _ _ (out f' h')
      rw [show O.answer (.has_type P env' f' (.FunctionType ts' u')) = true from h] at this
      cases this
    | true => exact (hadm f').1 h'

end Inox.FnTyping
