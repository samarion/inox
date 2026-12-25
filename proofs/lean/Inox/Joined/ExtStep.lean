/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Extensional
public import Inox.Joined.EqStep
public import Inox.Joined.ExtCanon
public import Inox.Joined.LamTR
public import Inox.TypedTerms.PairTypes
import all Inox.FEval
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Steps inside the bodies of lambdas that a constraint compares

An operand of an extensional equality may be a lambda whose body a step rewrites: `x => x + 0` is `x => x`.
The closures of the two lambdas are different values. They have the same results at all arguments of their
types (`SameT`), or results that are functions with this property, as those of curried lambdas do. So the
extensional equality of one with any function of its type is determined where that of the other is, with the
same answer (`ext_detC`), whatever the types of the arguments and of the results are. `extStep` takes such steps.

An extensional equality of an operand with itself, up to the names of the parameters of lambdas, holds wherever it
is decided (`sameOperands`), also where the operand is a curried lambda or has captures.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Simplified Inox.Bridge Inox.Closures Follow
open Inox.Lowered (exprEq exprEq_eq)

section
variable {O : Oracle} {P : Program}

/-! ## Values with the same results -/

/-- The values `f` and `g` of the type `T` are the same, or functions with such results at the same arguments,
with any answers to the questions about assumptions. -/
def SameT (O : Oracle) (P : Program) : Ty → Value → Value → Prop
  | .FunctionType Ts U, f, g => ∀ (qa : Question → Bool) (xs : List Value), TCWL O P Ts xs →
      (∀ m r, apply (O.withAnswers qa) P true m f xs = .Ok r →
        ∃ k r', apply (O.withAnswers qa) P true k g xs = .Ok r' ∧ SameT O P U r r') ∧
      ∀ m r', apply (O.withAnswers qa) P true m g xs = .Ok r' →
        ∃ k r, apply (O.withAnswers qa) P true k f xs = .Ok r ∧ SameT O P U r r'
  | _, f, g => f = g

theorem sameT_refl : ∀ (T : Ty) (v : Value), SameT O P T v v
  | .FunctionType _ U, _ => by
    rw [SameT]
    exact fun _ _ _ => ⟨fun m r h => ⟨m, r, h, sameT_refl U r⟩, fun m r h => ⟨m, r, h, sameT_refl U r⟩⟩
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _ | .StringType, _
  | .RoundingModeType, _ | .PropType, _ | .BVType _ _, _ | .FPType _ _, _ | .TypeParameter _, _
  | .TupleType _, _ | .SetType _, _ | .BagType _, _ | .MapType _ _, _ | .ADTType _ _, _
  | .RefinementType _ _ _, _ | .PiType _ _, _ | .SigmaType _ _, _ => by simp [SameT]

/-- Whether the semantics types only values of type-checked closures at the types of the arguments of the
functions of `T`, and of their results. -/
def argsOk (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (ctxTy fns cs ss) && argsOk fns cs ss U
  | _ => true

theorem open_tcwl (hO : O.Sound) (hTW : O.Answered) : ∀ {Ts : List Ty} {xs : List Value},
    Ts.all (ctxTy (progFuns P) (pCs P) (pSs P)) = true →
    openAns O (.have_types P (.Env [] []) xs Ts) = true → TCWL O P (erase_all Ts) xs
  | [], xs, _, h => by
    have h := open_types hTW h
    cases xs <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    exact .nil
  | T :: Ts, xs, hT, h => by
    have h := open_types hTW h
    cases xs with
    | nil => simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    | cons x xs =>
      simp only [Oracle.rhsWith, Bool.and_eq_true] at h
      simp only [List.all_cons, Bool.and_eq_true] at hT
      exact .cons (tcv_of_ctxTy hO hTW hT.1 h.1) (open_tcwl hO hTW hT.2 h.2)

/-! ## Their extensional equalities -/

/-- `f` has the result `r` at the arguments `xs`, with the answers `qa`. -/
def HasQ (O : Oracle) (P : Program) (qa : Question → Bool) (f : Value) (xs : List Value) (r : Value) : Prop :=
  ∃ n, apply (O.withAnswers qa) P true n f xs = .Ok r

theorem rhs_ext_closures (hO : O.Sound) (hE : IsExt P) {ps ps' : List Param} {b b' : Expr} {e e' : Env}
    (qa : Question → Bool) :
    O.rhsWith qa (.ext_equal P (.ClosureV ps b e) (.ClosureV ps' b' e')) = true ↔
      ∀ xs, qa (.have_types P (.Env [] []) xs (erase_all (O.resolve_all (env_types e) (param_types ps)))) = true →
        ((∀ r, ¬HasQ O P qa (.ClosureV ps b e) xs r) ∧ ∀ r, ¬HasQ O P qa (.ClosureV ps' b' e') xs r) ∨
        ∃ r y, HasQ O P qa (.ClosureV ps b e) xs r ∧ HasQ O P qa (.ClosureV ps' b' e') xs y ∧
          qa (.ext_equal P r y) = true := by
  have hQ := evalOk_withAnswers (P := P) hO qa
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  simp only [IsExt] at hE
  subst hE
  simp only [Oracle.rhsWith]
  simp only [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    decide_eq_false_iff_not, Inox.QEquiv.apply_with_eq]
  refine forall_congr' fun vs => ?_
  constructor
  · rintro (h | h | ⟨n, a, c, ⟨ha, hc⟩, he⟩) hvs
    · rw [hvs] at h; cases h
    · exact .inl ⟨fun a ⟨n, hn⟩ => (h n a).1 hn, fun a ⟨n, hn⟩ => (h n a).2 hn⟩
    · exact .inr ⟨a, c, ⟨n, ha⟩, ⟨n, hc⟩, he⟩
  · intro h
    cases hvs : qa (.have_types (.Program fs cs ss is .ExtensionalEquality ft) (.Env [] []) vs
        (erase_all (O.resolve_all (env_types e) (param_types ps)))) with
    | false => exact .inl rfl
    | true =>
      rcases h hvs with ⟨h1, h2⟩ | ⟨a, c, ⟨n, ha⟩, ⟨m, hc⟩, he⟩
      · exact .inr (.inl fun n a => ⟨fun h => h1 a ⟨n, h⟩, fun h => h2 a ⟨n, h⟩⟩)
      · exact .inr (.inr ⟨max n m, a, c, ⟨(hQ.apply (Int.le_max_left n m) _ _).ok ha,
          (hQ.apply (Int.le_max_right n m) _ _).ok hc⟩, he⟩)

theorem gen_isExt {q q' : Question} (h : Inox.Classes.Gen Inox.QEquiv.QE q q') : q.IsExt ↔ q'.IsExt := by
  induction h with
  | step h => cases h <;> simp [Question.IsExt]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sq_isExt {q q' : Question} (h : Inox.QEquiv.SQ q q') : q.IsExt ↔ q'.IsExt := by
  rcases h with rfl | h
  · rfl
  · exact gen_isExt h

open Classical in
/-- The answers `qa`, but to the extensional equalities those that determination gives, and `b` to the others. -/
noncomputable def extAns (O : Oracle) (b : Bool) (qa : Question → Bool) (q : Question) : Bool :=
  if q.IsExt then (if O.DetC Inox.QEquiv.SQ q (!b) then !b else b) else qa q

open Classical in
theorem extAns_consistent (hTW : O.Answered) {b : Bool} {qa : Question → Bool} (h : O.ConsistentC qa) :
    O.ConsistentC (extAns O b qa) := by
  refine ⟨fun q q' hq => ?_, fun q γ hd => ?_⟩
  · have e : O.DetC Inox.QEquiv.SQ q (!b) ↔ O.DetC Inox.QEquiv.SQ q' (!b) :=
      ⟨fun d => d.inv hTW.rhs_sq hq, fun d => d.inv hTW.rhs_sq (Inox.QEquiv.sq_equivalence.symm hq)⟩
    simp only [extAns, h.1 q q' hq]
    exact if_congr (sq_isExt hq) (if_congr e rfl rfl) rfl
  · unfold extAns
    split
    · split
      · next hn => exact hTW.detC_functional hn hd
      · next hn => cases b <;> cases γ <;> first | rfl | exact absurd hd hn
    · exact h.2 q γ hd

theorem extAns_apply {b : Bool} {qa : Question → Bool} {f : Value} {xs : List Value} {r : Value} :
    HasQ O P (extAns O b qa) f xs r ↔ HasQ O P qa f xs r := by
  unfold HasQ
  simp only [← Inox.QEquiv.apply_with_eq]
  rw [show (fun n => apply_with O (extAns O b qa) P true n f xs = .Ok r) =
    fun n => apply_with O qa P true n f xs = .Ok r from funext fun n => by
      rw [apply_with_congr' (qa' := qa) (fun _ => ⟨fun _ _ _ => by simp [extAns, Question.IsExt],
        fun _ _ _ => by simp [extAns, Question.IsExt]⟩)]]

/-- **The extensional equality of functions with the same results is determined alike**, with the same answer. -/
theorem ext_detC (hO : O.Sound) (hTW : O.Answered) : ∀ {T : Ty}, erase T = T →
    argsOk (progFuns P) (pCs P) (pSs P) T = true → ∀ {f f' g g' : Value}, TCW O P T f → TCW O P T f' →
    TCW O P T g → TCW O P T g' → SameT O P T f f' → SameT O P T g g' → ∀ {β : Bool},
    O.DetC Inox.QEquiv.SQ (.ext_equal P f g) β → O.DetC Inox.QEquiv.SQ (.ext_equal P f' g') β
  | .FunctionType Ts U, hT, hA, f, f', g, g', tf, tf', tg, tg', hf, hg, β, hd => by
    have hT : erase_all Ts = Ts ∧ erase U = U := by simpa only [erase, Ty.FunctionType.injEq] using hT
    simp only [argsOk, Bool.and_eq_true] at hA
    rw [SameT] at hf hg
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure tf
    obtain ⟨ps', b', e', rfl⟩ := tcv_closure tf'
    obtain ⟨qs, c, d, rfl⟩ := tcv_closure tg
    obtain ⟨qs', c', d', rfl⟩ := tcv_closure tg'
    by_cases hE : IsExt P
    swap
    · refine hd.of_rhs fun qa => ?_
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      cases eq
      · rfl
      · exact absurd rfl hE
    have ht := tcv_params hO.toSoundRest tf
    have ht' := tcv_params hO.toSoundRest tf'
    -- the results are of the type of the results
    have typed : ∀ {qa : Question → Bool} {h : Value} {xs : List Value} {r : Value}, TCW O P (.FunctionType Ts U) h →
        TCWL O P Ts xs → HasQ O P qa h xs r → TCW O P U r := fun {qa h xs r} hh hx ⟨n, hn⟩ =>
      have hQ := evalOk_withAnswers (P := P) hO qa
      tcva_apply (fun _ => tcva_eval_at hQ.rest hQ.call _) hh hx hn
    refine .closed ⟨O.DetC Inox.QEquiv.SQ, fun _ _ h => h, fun _ _ _ _ hq h h' =>
      h.classFun Inox.QEquiv.sq_equivalence hTW.rhs_sq hq h', fun qa hr he => ?_⟩
    have hqa : O.ConsistentC qa := ⟨hr, he⟩
    have args : ∀ {xs}, qa (.have_types P (.Env [] []) xs Ts) = true → TCWL O P Ts xs := fun h => by
      have := open_tcwl hO hTW hA.1 (openAns_of hqa h)
      rwa [hT.1] at this
    cases β with
    | true =>
      have h := hd.rhs (extAns_consistent (b := false) hTW hqa)
      rw [rhs_ext_closures hO hE, ht] at h
      rw [rhs_ext_closures hO hE, ht']
      intro xs hx
      have hx' := args hx
      rcases h xs (by simpa [extAns, Question.IsExt] using hx) with ⟨h1, h2⟩ | ⟨r, y, h1, h2, h3⟩
      · refine .inl ⟨fun r ⟨n, hn⟩ => ?_, fun r ⟨n, hn⟩ => ?_⟩
        · obtain ⟨k, r', hk, -⟩ := (hf qa xs hx').2 n r hn
          exact h1 r' (extAns_apply.2 ⟨k, hk⟩)
        · obtain ⟨k, r', hk, -⟩ := (hg qa xs hx').2 n r hn
          exact h2 r' (extAns_apply.2 ⟨k, hk⟩)
      · have h1 := extAns_apply.1 h1
        have h2 := extAns_apply.1 h2
        obtain ⟨n, h1'⟩ := id h1
        obtain ⟨m, h2'⟩ := id h2
        obtain ⟨k, r', hk, sr⟩ := (hf qa xs hx').1 n r h1'
        obtain ⟨j, y', hj, sy⟩ := (hg qa xs hx').1 m y h2'
        refine .inr ⟨r', y', ⟨k, hk⟩, ⟨j, hj⟩, he _ _ ?_⟩
        refine ext_detC hO hTW hT.2 hA.2 (typed tf hx' h1) (typed tf' hx' ⟨k, hk⟩) (typed tg hx' h2)
          (typed tg' hx' ⟨j, hj⟩) sr sy ?_
        simpa [extAns, Question.IsExt] using h3
    | false =>
      have h := hd.rhs (extAns_consistent (b := true) hTW hqa)
      rw [← Bool.not_eq_true] at h ⊢
      refine fun h' => h ?_
      rw [rhs_ext_closures hO hE, ht'] at h'
      rw [rhs_ext_closures hO hE, ht]
      intro xs hx
      have hx : qa (.have_types P (.Env [] []) xs Ts) = true := by simpa [extAns, Question.IsExt] using hx
      have hx' := args hx
      rcases h' xs hx with ⟨h1, h2⟩ | ⟨r', y', h1, h2, h3⟩
      · refine .inl ⟨fun r hr => ?_, fun r hr => ?_⟩
        · obtain ⟨n, hn⟩ := extAns_apply.1 hr
          obtain ⟨k, r', hk, -⟩ := (hf qa xs hx').1 n r hn
          exact h1 r' ⟨k, hk⟩
        · obtain ⟨n, hn⟩ := extAns_apply.1 hr
          obtain ⟨k, r', hk, -⟩ := (hg qa xs hx').1 n r hn
          exact h2 r' ⟨k, hk⟩
      · obtain ⟨n, h1'⟩ := id h1
        obtain ⟨m, h2'⟩ := id h2
        obtain ⟨k, r, hk, sr⟩ := (hf qa xs hx').2 n r' h1'
        obtain ⟨j, y, hj, sy⟩ := (hg qa xs hx').2 m y' h2'
        refine .inr ⟨r, y, extAns_apply.2 ⟨k, hk⟩, extAns_apply.2 ⟨j, hj⟩, ?_⟩
        have : ¬O.DetC Inox.QEquiv.SQ (.ext_equal P r y) false := fun hf' => by
          have := he _ _ (ext_detC hO hTW hT.2 hA.2 (typed tf hx' ⟨k, hk⟩) (typed tf' hx' h1) (typed tg hx' ⟨j, hj⟩)
            (typed tg' hx' h2) sr sy hf')
          rw [h3] at this; cases this
        simp [extAns, Question.IsExt, this]
  | .IntegerType, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .BooleanType, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .UnitType, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .CharType, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .RealType, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .StringType, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .RoundingModeType, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .PropType, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .BVType _ _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .FPType _ _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .TypeParameter _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .TupleType _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .SetType _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .BagType _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .MapType _ _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .ADTType _ _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .RefinementType _ _ _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd
  | .PiType _ _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd | .SigmaType _ _, _, _, _, _, _, _, _, _, _, _, hf, hg, _, hd => by
    simp only [SameT] at hf hg
    exact hf ▸ hg ▸ hd

/-! ## Operands that are the same -/

/-- The types at which `ext_refl` shows values extensionally equal to themselves: the first-order ones, tuples of such
types, and the types of functions to such types. -/
def reflTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType _ U => reflTy cs ss U
  | .TupleType Ts => Ts.attach.all fun T => reflTy cs ss T.1
  | T => foTy ss (foSorts cs ss) T
termination_by T => sizeOf T
decreasing_by all_goals first | (have := List.sizeOf_lt_of_mem T.2; simp only [Ty.TupleType.sizeOf_spec]; omega) | (simp only [Ty.FunctionType.sizeOf_spec]; omega)

/-- Whether the semantics types only values of type-checked closures at the types of the arguments of the functions
in the parts of `T` (`argsOk`). -/
def partArgsOk (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (ctxTy fns cs ss) && partArgsOk fns cs ss U
  | .TupleType Ts => Ts.attach.all fun T => partArgsOk fns cs ss T.1
  | _ => true
termination_by T => sizeOf T
decreasing_by all_goals first | (have := List.sizeOf_lt_of_mem T.2; simp only [Ty.TupleType.sizeOf_spec]; omega) | (simp only [Ty.FunctionType.sizeOf_spec]; omega)

/-- **A value is extensionally equal to itself**, where the program compares functions by their values. -/
theorem ext_refl (hO : O.Sound) (hTW : O.Answered) (hEC : O.ExtCoherent) (hE : IsExt P) : ∀ (n : Nat) (T : Ty), sizeOf T < n →
    erase T = T → reflTy (pCs P) (pSs P) T = true → partArgsOk (progFuns P) (pCs P) (pSs P) T = true →
    ∀ {v : Value}, TCW O P T v → O.ext_equal P v v = true := by
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
  intro T hn hT hS hA v hv
  have fo : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true → O.ext_equal P v v = true := fun h =>
    (ext_canonD hO hEC (sizeOf v + 1) T v v (by omega) (by omega) h (tcv_valTy hv) (tcv_valTy hv)).2 rfl
  cases T <;> try (exact fo (by simpa only [reflTy] using hS))
  case TupleType Ts =>
    simp only [reflTy, partArgsOk, List.all_eq_true] at hS hA
    simp only [erase, Ty.TupleType.injEq] at hT
    simp only [Ty.TupleType.sizeOf_spec] at hn
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple hv
    rw [ext_tuple hEC]
    have key : ∀ (Us : List Ty) (ys : List Value), (∀ U ∈ Us, U ∈ Ts) → erase_all Us = Us → TCWL O P Us ys →
        all_ext_equal O P ys ys = true := by
      intro Us
      induction Us with
      | nil => intro ys _ _ h; cases h; simp [all_ext_equal]
      | cons U Us ihU =>
        intro ys hm he h
        simp only [erase_all, List.cons.injEq] at he
        cases h with
        | cons h hs =>
        have hU := hm U (.head _)
        exact all_ext_cons.2 ⟨ih U (by have := List.sizeOf_lt_of_mem hU; omega) he.1 (hS ⟨U, hU⟩ (List.mem_attach _ _))
          (hA ⟨U, hU⟩ (List.mem_attach _ _)) h, ihU _ (fun U h => hm U (.tail _ h)) he.2 hs⟩
    exact key Ts xs (fun _ h => h) hT hx
  case FunctionType Ts U =>
    simp only [reflTy, partArgsOk, Bool.and_eq_true] at hS hA
    simp only [erase, Ty.FunctionType.injEq] at hT
    simp only [Ty.FunctionType.sizeOf_spec] at hn
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure hv
    rw [ext_equal_closure hO hE (hEC P _ _), tcv_params hO.toSoundRest hv]
    intro xs hx
    have hx' : TCWL O P Ts xs := by
      have := open_tcwl hO hTW hA.1 (openAns_of (qa := O.answer) ⟨hTW.respecting, hTW.detC⟩ hx)
      rwa [hT.1] at this
    by_cases hr : ∃ r, Has O P (.ClosureV ps b e) xs r
    · obtain ⟨r, m, hm⟩ := hr
      have hQ := evalOk_of_sound (P := P) hO
      exact .inr ⟨r, r, ⟨m, hm⟩, ⟨m, hm⟩, ih U (by omega) hT.2 hS hA.2
        (tcva_apply (fun _ => tcva_eval_at hQ.rest hQ.call _) hv hx' hm)⟩
    · exact .inl ⟨fun r h => hr ⟨r, h⟩, fun r h => hr ⟨r, h⟩⟩

/-- Whether `e` is the extensional equality of an operand with itself, up to the names of the parameters of lambdas,
where the program compares functions by their values. -/
def sameOperands (cs : List Constructor) (ss : List ADTSort) (gt : Expr → List (Callee × List Ty × List Ty × Ty))
    (fns : List FunDef) (fe : Bool) (Γ : List (Id × Ty)) : Expr → Bool
  | .ExtEquals a b => fe && (Inox.Lowered.exprEq 1000 a b || (match a, b with
        | .Lambda ps c, .Lambda ps' c' =>
          (Inox.TypedTerms.pairEx (exprDepth c + 2) [] [] [] (.Lambda ps c) (.Lambda ps' c')).join.any fun xs => xs.all fun | .IdPair x y => x == y
        | _, _ => false)) &&
      inCtx Γ a && (tcE cs ss (gt a) [] Γ a).any fun T => reflTy cs ss (erase T) && partArgsOk fns cs ss (erase T)
  | _ => false

theorem sameOperands_true (hO : O.Sound) (hTW : O.Answered) (hEC : O.ExtCoherent)
    {gt : Expr → List (Callee × List Ty × List Ty × Ty)} (hG : ∀ e, GTSub P (gt e)) {fe : Bool} (hfe : fe = true → IsExt P)
    {Γ : List (Id × Ty)} {e : Expr} (h : sameOperands (pCs P) (pSs P) gt (progFuns P) fe Γ e = true)
    (Fs : List Fact) : RefinesH O P (CtxH O P Γ) Fs e (.BooleanLiteral true) := by
  unfold sameOperands at h
  split at h
  swap
  · cases h
  next a b =>
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hf, hs⟩, hi⟩, hT⟩ := h
  obtain ⟨T, hT, hS⟩ : ∃ T, tcE (pCs P) (pSs P) (gt a) [] Γ a = some T ∧
    (reflTy (pCs P) (pSs P) (erase T) && partArgsOk (progFuns P) (pCs P) (pSs P) (erase T)) = true := by
      simpa only [Option.any_eq_true] using hT
  rw [Bool.and_eq_true] at hS
  intro n env r _ hH ht
  obtain ⟨vars, rfl, -⟩ := id hH
  rw [ftruthA] at ht
  split at ht <;> try cases ht
  next v hv =>
  split at ht <;> try cases ht
  next w hw =>
  split at ht
  swap
  · cases ht
  cases ht
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  obtain ⟨hB, hV, hk⟩ := ctxH_keep ansAsm_mix hH
  have tv : TCW O P (erase T) v := by
    have hv := hv
    rw [hk a hi] at hv
    exact tcv_oracle (tcv_eval_sub hE.rest hE.call n (hG _) hT hV (fun x _ => hB x) tyAgree_nil hv)
  have self := ext_refl hO hTW hEC (hfe hf) _ (erase T) (Nat.lt_succ_self _) (erase_erase T) hS.1 hS.2 tv
  -- the values of the operands are equivalent
  have ev : Inox.Equivalent.EV v w := by
    rcases Bool.or_eq_true _ _ ▸ hs with hs | hs
    · cases exprEq_eq _ _ _ hs
      rw [hv] at hw; cases hw
      exact Inox.Equivalent.eqv_refl v
    · split at hs
      swap
      · cases hs
      next ps c ps' c' =>
      rw [Option.any_eq_true] at hs
      obtain ⟨xs, hp, hx⟩ := hs
      have hp := Inox.TypedTerms.pairEx_eq (Option.join_eq_some_iff.mp hp)
      rw [fevalA] at hv hw
      cases hv; cases hw
      refine clo_ev_pairs hp fun x y hm => ?_
      have : x = y := by simpa using List.all_eq_true.1 hx _ hm
      subst this
      obtain ⟨f1, f2⟩ := Inox.Equivalent.fr_expr hp hm
      rw [Inox.Canon.lookup_sort_trim f1, Inox.Canon.lookup_sort_trim f2]
      cases lookup_var vars x with
      | Ok u => exact Inox.Equivalent.eqv_refl u
      | _ => trivial
  have : O.ext_equal P v w = O.ext_equal P v v :=
    hTW.respecting _ _ (.inr (.step (.ext_equal (Inox.Equivalent.eqv_refl v) (Inox.Equivalent.eqv_symm ev))))
  exact ⟨0, by rw [this, self]; exact Inox.FMono.ftruth_of_bool (by rw [fevalA])⟩

/-! ## The steps -/

section
variable (cs : List Constructor) (ss : List ADTSort) (gt : Expr → List (Callee × List Ty × List Ty × Ty))
  (fns : List FunDef)

/-- The function `e` of the type `T` after the step `s` at the position `p` of it, in the body of the lambdas that
it is, where the variables have values of the types `Γ`: the results of the body are kept both ways (`typedStep`). -/
def lamStep (s : Step) : List Nat → List (Id × Ty) → Ty → Expr → Option Expr
  | 2 :: p, Γ, .FunctionType Ts U, .Lambda ps b =>
    if Inox.Lowered.tysEqB Ts (erase_all (param_types ps)) then
      (lamStep s p (parCtx (ctxTy fns cs ss) Γ ps) U b).map (.Lambda ps ·)
    else none
  | p, Γ, _, e => typedStep cs ss gt fns Γ e { s with pos := p }

/-- The operand `a` of an extensional equality with `b` after the step `s` at the position `p` of it (`lamStep`). -/
def stepSide (Γ : List (Id × Ty)) (s : Step) (p : List Nat) (a b : Expr) : Option Expr :=
  let GT := gt (.Tuple [a, b, s.result])
  if inCtx Γ a && inCtx Γ b then
    (tcE cs ss GT [] Γ a).bind fun T => (tcE cs ss GT [] Γ b).bind fun T' =>
      if ebeq (erase T) (erase T') && argsOk fns cs ss (erase T) then
        (lamStep cs ss gt fns s p Γ (erase T) a).bind fun a' =>
          if inCtx Γ a' && (tcE cs ss GT [] Γ a').any (fun U => ebeq (erase T) (erase U)) then some a' else none
      else none
  else none

/-- The extensional equality `e` after the step `s`, in the bodies of the lambdas that it compares. -/
def extStep (Γ : List (Id × Ty)) (s : Step) (e : Expr) : Option Expr :=
  match s.pos, e with
  | 1 :: p, .ExtEquals a b => (stepSide cs ss gt fns Γ s p a b).map (.ExtEquals · b)
  | 2 :: p, .ExtEquals a b => (stepSide cs ss gt fns Γ s p b a).map (.ExtEquals a ·)
  | _, _ => none

end

/-- Values of the types of the parameters are values of the types of the variables in the body. -/
theorem parTys_typed {ok : Ty → Bool} {vars : List Binding} :
    ∀ {ps : List Param} {vs : List Value} {bs : List Binding}, TCWL O P (erase_all (param_types ps)) vs →
      bind_all (param_ids ps) vs = .Ok bs → CtxH O P (parTys ok ps) (.Env [] (append_env bs vars))
  | [], _, _, _, _ => ⟨_, rfl, fun x T h => by simp [parTys, ibVarTy] at h⟩
  | .Param x T :: ps, [], _, _, hb => by simp [param_ids, bind_all] at hb
  | .Param x T :: ps, v :: vs, bs, hp, hb => by
    simp only [param_types, erase_all] at hp
    cases hp with
    | cons hv hp =>
    simp only [param_ids, bind_all] at hb
    split at hb
    · next bs' hbs =>
      cases hb
      obtain ⟨_, e, ih⟩ := ctxH_drop (xs := [x]) (vars' := .Binding x v :: append_env bs' vars)
        (parTys_typed (ok := ok) (vars := vars) hp hbs) fun y hy => by
          simp only [List.mem_singleton] at hy
          simp only [lookup_var, hy, dite_false]
      cases e
      refine ⟨_, rfl, fun y U hy => ?_⟩
      simp only [append_env]
      rw [parTys, ibVarTy_or] at hy
      rcases Option.or_eq_some_iff.1 hy with hy | ⟨_, hy⟩
      · split at hy
        · simp only [ibVarTy] at hy
          split at hy
          · next e =>
            cases hy; subst e
            exact ⟨v, by simp [lookup_var], hv⟩
          · cases hy
        · simp [ibVarTy] at hy
      · exact ih y U hy
    · cases hb
    · cases hb

theorem parCtx_typed {ok : Ty → Bool} {Γ : List (Id × Ty)} {ps : List Param} {vars bs : List Binding}
    {vs : List Value} (hH : CtxH O P Γ (.Env [] vars)) (hv : TCWL O P (erase_all (param_types ps)) vs)
    (hb : bind_all (param_ids ps) vs = .Ok bs) : CtxH O P (parCtx ok Γ ps) (.Env [] (append_env bs vars)) := by
  obtain ⟨_, e, h1⟩ := parTys_typed (ok := ok) (vars := vars) hv hb
  cases e
  obtain ⟨_, e, h2⟩ := ctxH_drop (vars' := append_env bs vars) hH
    fun y hy => Inox.Bridge.lookup_bind_not vars hb hy
  cases e
  refine ⟨_, rfl, fun x T hx => ?_⟩
  rw [parCtx, ibVarTy_or] at hx
  rcases Option.or_eq_some_iff.1 hx with hx | ⟨_, hx⟩
  · exact h1 x T hx
  · exact h2 x T hx

/-- `e'` has the values of `e` up to `SameT`, and only these, where the variables have values of the types `Γ`. -/
def SameE (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (T : Ty) (e e' : Expr) : Prop :=
  ∀ (qa : Question → Bool) (env : Env), CtxH O P Γ env →
    (∀ m v, eval (O.withAnswers qa) P true m env e = .Ok v →
      ∃ k v', eval (O.withAnswers qa) P true k env e' = .Ok v' ∧ SameT O P T v v') ∧
    ∀ m v', eval (O.withAnswers qa) P true m env e' = .Ok v' →
      ∃ k v, eval (O.withAnswers qa) P true k env e = .Ok v ∧ SameT O P T v v'

theorem lamStep_same (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {s : Step} : ∀ (p : List Nat) (Γ : List (Id × Ty)) (T : Ty) (e e' : Expr),
      lamStep (pCs P) (pSs P) gt (progFuns P) s p Γ T e = some e' → SameE O P Γ T e e' := by
  have leaf : ∀ {Γ : List (Id × Ty)} {T : Ty} {e e' : Expr} {s : Step},
      typedStep (pCs P) (pSs P) gt (progFuns P) Γ e s = some e' → SameE O P Γ T e e' := fun h qa env hH => by
    obtain ⟨h1, h2⟩ := typedStep_vals (Fs := []) hO hG h
    exact ⟨fun m v hv => let ⟨k, hk⟩ := h1 qa env hH (by simp) m v hv; ⟨k, v, hk, sameT_refl _ _⟩,
      fun m v hv => let ⟨k, hk⟩ := h2 qa env hH (by simp) m v hv; ⟨k, v, hk, sameT_refl _ _⟩⟩
  intro p Γ T e
  fun_induction lamStep (pCs P) (pSs P) gt (progFuns P) s p Γ T e with
  | case1 p Γ Ts U ps b hT ih =>
    intro e' h
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
    have ih := ih b' hb
    have hT := Inox.Lowered.tysEqB_eq hT
    intro qa env hH
    obtain ⟨vars, rfl, -⟩ := id hH
    -- the closures of the two lambdas
    have clo : SameT O P (.FunctionType Ts U) (.ClosureV ps b (capture (.Env [] vars) (.Lambda ps b)))
        (.ClosureV ps b' (capture (.Env [] vars) (.Lambda ps b'))) := by
      rw [SameT]
      intro qa xs hx
      subst hT
      have hQ := evalOk_withAnswers (P := P) hO qa
      cases hb : bind_all (param_ids ps) xs with
      | Ok bs =>
        have ih := ih qa _ (parCtx_typed (ok := ctxTy (progFuns P) (pCs P) (pSs P)) hH hx hb)
        have run : ∀ (c : Expr) (m : Int), 0 < m → apply (O.withAnswers qa) P true m
            (.ClosureV ps c (capture (.Env [] vars) (.Lambda ps c))) xs =
              eval (O.withAnswers qa) P true (m - 1) (.Env [] (append_env bs vars)) c := fun c m hm => by
          rw [show capture (.Env [] vars) (.Lambda ps c) = .Env [] (env_vars (capture (.Env [] vars) (.Lambda ps c)))
            from rfl, apply, dite_eq_right (by omega)]
          simp only [hb, eval_captured hb]
        have pos : ∀ {c : Expr} {m : Int} {r : Value}, apply (O.withAnswers qa) P true m
            (.ClosureV ps c (capture (.Env [] vars) (.Lambda ps c))) xs = .Ok r → 0 < m := fun {c m r} h => by
          refine Classical.byContradiction fun hm => ?_
          rw [show capture (.Env [] vars) (.Lambda ps c) = .Env [] (env_vars (capture (.Env [] vars) (.Lambda ps c)))
            from rfl, apply, dite_eq_left (by omega)] at h
          cases h
        have back : ∀ {c : Expr} {k : Int} {r : Value},
            eval (O.withAnswers qa) P true k (.Env [] (append_env bs vars)) c = .Ok r →
              apply (O.withAnswers qa) P true (max k 0 + 1)
                (.ClosureV ps c (capture (.Env [] vars) (.Lambda ps c))) xs = .Ok r := fun {c k r} h => by
          rw [run c _ (by omega)]
          exact (hQ.eval (by omega) _ _).ok h
        refine ⟨fun m r hr => ?_, fun m r hr => ?_⟩
        · rw [run _ _ (pos hr)] at hr
          obtain ⟨k, r', hk, hs⟩ := ih.1 _ r hr
          exact ⟨_, r', back hk, hs⟩
        · rw [run _ _ (pos hr)] at hr
          obtain ⟨k, r', hk, hs⟩ := ih.2 _ r hr
          exact ⟨_, r', back hk, hs⟩
      | _ =>
        have no : ∀ {c : Expr} {E : Env} {m : Int} {r : Value},
            apply (O.withAnswers qa) P true m (.ClosureV ps c E) xs ≠ .Ok r := fun {c E m r} h => by
          obtain ⟨tys, vs⟩ := E
          rw [apply] at h
          split at h
          · cases h
          · simp only [hb] at h; cases h
        exact ⟨fun _ _ h => absurd h no, fun _ _ h => absurd h no⟩
    refine ⟨fun m v hv => ?_, fun m v hv => ?_⟩
    all_goals
      rw [eval] at hv
      cases hv
      exact ⟨0, _, by rw [eval], clo⟩
  | case2 => intro _ h; cases h
  | case3 => exact fun _ h => leaf h

/-- The operand after the step has a value of `SameT`, of the type of the other operand, that is compared alike. -/
theorem stepSide_same (hO : O.Sound) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {Γ : List (Id × Ty)} {s : Step} {p : List Nat} {a b a' : Expr}
    (h : stepSide (pCs P) (pSs P) gt (progFuns P) Γ s p a b = some a') :
    ∃ T, erase T = T ∧ argsOk (progFuns P) (pCs P) (pSs P) T = true ∧ ∀ env, CtxH O P Γ env →
      ∀ m v w, feval noGraph O P m env a = .Ok v → feval noGraph O P m env b = .Ok w →
        ∃ k v', feval noGraph O P k env a' = .Ok v' ∧ SameT O P T v v' ∧ TCW O P T v ∧ TCW O P T v' ∧ TCW O P T w := by
  simp only [stepSide, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq, Bool.and_eq_true] at h
  obtain ⟨⟨ia, ib⟩, T, ta, T', tb, ⟨he, hA⟩, a1, hs, ⟨ia', ha⟩, rfl⟩ := h
  obtain ⟨U, ta', he'⟩ : ∃ U, tcE (pCs P) (pSs P) (gt (.Tuple [a, b, s.result])) [] Γ a1 = some U ∧
    ebeq (erase T) (erase U) = true := by simpa only [Option.any_eq_true] using ha
  have he := ebeq_sound he
  have he' := ebeq_sound he'
  refine ⟨erase T, erase_erase T, hA, fun env hH m v w hv hw => ?_⟩
  obtain ⟨vars, rfl, -⟩ := id hH
  have hE := evalOk_withAnswers (P := P) hO (mixAns O P)
  obtain ⟨hB, hV, hk⟩ := ctxH_keep ansAsm_mix hH
  have ty : ∀ {c : Expr} {T : Ty} {n : Int} {v : Value}, inCtx Γ c = true →
      tcE (pCs P) (pSs P) (gt (.Tuple [a, b, s.result])) [] Γ c = some T →
      feval noGraph O P n (.Env [] vars) c = .Ok v → TCW O P (erase T) v := fun {c T n v} hi hT hv => by
    rw [hk c hi] at hv
    exact tcv_oracle (tcv_eval_sub hE.rest hE.call n (hG _) hT hV (fun x _ => hB x) tyAgree_nil hv)
  have hv' := hv
  rw [feval_mix] at hv'
  obtain ⟨k, v', hk', hs⟩ := (lamStep_same hO hG _ _ _ _ _ hs (mixAns O P) _ hH).1 m v hv'
  rw [← feval_mix] at hk'
  exact ⟨k, v', hk', hs, ty ia ta hv, he' ▸ ty ia' ta' hk', he ▸ ty ib tb hw⟩

/-- **A step in the bodies of the lambdas that an extensional equality compares** keeps whether it holds. -/
theorem extStep_refines (hO : O.Sound) (hTW : O.Answered) {gt : Expr → List (Callee × List Ty × List Ty × Ty)}
    (hG : ∀ e, GTSub P (gt e)) {Γ : List (Id × Ty)} {s : Step} {e e' : Expr}
    (h : extStep (pCs P) (pSs P) gt (progFuns P) Γ s e = some e') (Fs : List Fact) :
    RefinesH O P (CtxH O P Γ) Fs e e' := by
  have wfc : ∀ {f g : Value}, O.Det (.ext_equal P f g) (O.ext_equal P f g) ∨ O.WFC (.ext_equal P f g) →
      O.DetC Inox.QEquiv.SQ (.ext_equal P f g) (O.ext_equal P f g) := fun h => by
    rcases h with h | ⟨β, h⟩
    · exact hTW.detC_of_det h
    · have : O.ext_equal P _ _ = β := hTW.detC _ _ h
      exact this ▸ h
  have mono : ∀ {m k : Int} {env : Env} {c : Expr} {v : Value}, m ≤ k → feval noGraph O P m env c = .Ok v →
      feval noGraph O P k env c = .Ok v := fun hm hv => by
    rw [feval_mix] at hv ⊢
    exact ((evalOk_withAnswers (P := P) hO (mixAns O P)).eval hm _ _).ok hv
  -- the equality of the values after the step
  have key : ∀ {a b a' b' : Expr} {env : Env} {k : Int} {f g f' g' : Value} {r : Bool},
      O.DetC Inox.QEquiv.SQ (.ext_equal P f' g') r → feval noGraph O P k env a' = .Ok f' →
      feval noGraph O P k env b' = .Ok g' → ftruth noGraph O P k env (.ExtEquals a' b') = .Ok r :=
    fun {_ _ a' b' env k _ _ f' g' r} hd ha hb => by
    have he : O.ext_equal P f' g' = r := hTW.detC _ _ hd
    rw [ftruthA]
    simp only [ha, hb]
    rw [dite_eq_left_of_eq_true (eq_true (.inr ⟨r, hd⟩)), he]
  intro n env r _ hH ht
  unfold extStep at h
  split at h
  · next p a b _ =>
    obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨T, hT, hA, hs⟩ := stepSide_same hO hG ha
    rw [ftruthA] at ht
    split at ht <;> try cases ht
    next f hf =>
    split at ht <;> try cases ht
    next g hg =>
    split at ht
    swap
    · cases ht
    next hd =>
    cases ht
    obtain ⟨k, f', hf', sf, t1, t2, t3⟩ := hs env hH n f g hf hg
    exact ⟨max n k, key (a := a) (b := b) (f := f) (g := g) (ext_detC hO hTW hT hA t1 t2 t3 t3 sf (sameT_refl _ _) (wfc hd))
      (mono (Int.le_max_right _ _) hf') (mono (Int.le_max_left _ _) hg)⟩
  · next p a b _ =>
    obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨T, hT, hA, hs⟩ := stepSide_same hO hG hb
    rw [ftruthA] at ht
    split at ht <;> try cases ht
    next f hf =>
    split at ht <;> try cases ht
    next g hg =>
    split at ht
    swap
    · cases ht
    next hd =>
    cases ht
    obtain ⟨k, g', hg', sg, t1, t2, t3⟩ := hs env hH n g f hg hf
    exact ⟨max n k, key (a := a) (b := b) (f := f) (g := g) (ext_detC hO hTW hT hA t3 t3 t1 t2 (sameT_refl _ _) sg (wfc hd))
      (mono (Int.le_max_left _ _) hf) (mono (Int.le_max_right _ _) hg')⟩
  · cases h

end

end Inox.Joined
