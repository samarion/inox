/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Reached.FailInst
import Inox.Entailed
import Inox.Quant
import Inox.QuantSubst
import Inox.Source

/-!
# The instances of a quantifier whose body can't get stuck where a literal is false

A universal quantifier that is true skips the instances whose evaluation gets stuck, and the
template of a quantifier gives "the instance holds or `l` does", where `l` is the literal of the
failure of the body. `stuckInst` accepts such an instance for bodies of any types: each operation of
the body that may get stuck (`safeE`) has a term that is true where it doesn't (`riskLit`), and that
term follows from the clauses where `l` is false (`riskE`). The divisions, the selections of fields,
the assumptions, the calls and the applications of function values are such operations.
-/

namespace Inox.Bridge

open Eo
open SmtEval
open Smtm
open Inox.Fresh
open Inox.Extend
open Inox.Model
open Inox.Semantics

variable [FunTyping] [FunCodes]

/-- A term and its value where the operation `e` doesn't get stuck on operands that have values: the
divisor isn't zero, the value has the field, the assumption holds, or the failure term of the call
(`failK`) or of the application (`FailSig`) is false. -/
def riskLit (D : List Data) (S : List Sig) (B : List (Sig × Expr)) (Γ : List (Id × Ty)) :
    Expr → Option (SmtTerm × Bool)
  | .Division _ b | .Remainder _ b | .Modulo _ b => match tyE D S Γ b with
    | .IntegerType => some (.eq (tr D S Γ b) (tr D S Γ (.IntegerLiteral 0)), false)
    | .RealType => some (.eq (tr D S Γ b) (tr D S Γ (.FractionLiteral 0 1)), false)
    | _ => none
  | .ADTSelector a x => (findSel D x).bind fun (d, i, _, _) => (d.ctors[i]?).map fun c =>
      (tr D S Γ (.IsConstructor a c.1), true)
  | .Assume p (.BooleanLiteral true) => some (tr D S Γ p, true)
  | .FunctionInvocation f [] args =>
    (failK D S B (B.length + 1) f (trs D S Γ args)).map fun t => (t, false)
  | .Application f args => match tyE D S Γ f with
    | .FunctionType As U => (findFail S As U).map fun sF =>
        (spine (.UConst (nm sF.name) (sF.toDef D).ty) (tr D S Γ f :: trs D S Γ args), false)
    | _ => none
  | _ => none

/-- The operation `e` doesn't get stuck where the facts `Φ` hold, by the clauses `C` and the
literals `K`: they give its literal (`riskLit`) its value, with the terms `us` for the parameters
`ps`. -/
def riskE (D : List Data) (S : List Sig) (B : List (Sig × Expr)) (ps : List (Id × Ty))
    (us : List SmtTerm) (C : List SmtTerm) (K : List (SmtTerm × Bool)) : Risks := fun Φ Γ e =>
  match riskLit D S B Γ e with
  | some (t, b) =>
    let σ := bindParams (ptys D ps) us
    let Kf := (Φ.filter fun p => decide (infer D S Γ p.1 = some .bool)).map fun p =>
      (substSmt σ (tr D S Γ p.1), p.2)
    noBinder t && entailedBy [] C (Kf ++ K) (if b then substSmt σ t else .not (substSmt σ t))
  | none => false

/-- The instance `ψ` of the quantifier `p` at the terms `us` is true where `p` is and the literals
`K` have their values, by the clauses `C`: it is the body with `us` for the parameters, or follows
from it, and the body doesn't get stuck there, or nowhere (`fsafeB`). -/
def stuckInst (D : List Data) (S : List Sig) (B : List (Sig × Expr)) (Γ : List (Id × Ty))
    (C : List SmtTerm) (K : List (SmtTerm × Bool)) (us : List SmtTerm) (ψ : SmtTerm) :
    Expr → Bool
  | .Forall qs b =>
    let ps := paramPairs qs
    let t := tr D S (ps ++ Γ) b
    let φ := substSmt (bindParams (ptys D ps) us) t
    paramsB (ptys D ps) us && noVarB t && (decide (φ = ψ) || entailedBy [] C [(φ, true)] ψ) &&
      (safeB D S (ps ++ Γ) b ||
        dataCheck D && safeE D S (riskE D S B ps us C K) [] (ps ++ Γ) b)
  | _ => false

section Spec
variable {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- An operation whose literal has its value, on operands that don't get stuck, doesn't. -/
theorem riskLit_spec (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) {B : List (Sig × Expr)}
    (hBs : ∀ q ∈ B, q.1 ∈ S ∧ HasBody G P q.1 q.2 ∧ HasTy D S q.1.params q.2 q.1.ret)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M : SmtModel} (hw : model_wf M)
    (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M) {e : Expr} {T : Ty}
    (h : HasTy D S Γ e T) {t : SmtTerm} {b' : Bool} (ht : riskLit D S B Γ e = some (t, b'))
    (hv : __smtx_model_eval M t = .Boolean b') {n : Int}
    (ho : ∀ a ∈ operands e, feval G O P n env a ≠ .Stuck) : feval G O P n env e ≠ .Stuck := by
  have hPD : ProgData D P := hP.data
  have hct := call_ty' hO hty hS hP n
  have hev := fun {e : Expr} {T : Ty} (h : HasTy D S Γ e T) => ev hO hty hS hPD hct h env
  intro hst
  -- the divisor of a division that gets stuck on operands that don't is zero
  have hdiv : ∀ {b : Expr} {z : Expr} {U : Ty} {w : Value}, HasTy D S Γ b U → HasTy D S Γ z U →
      feval G O P n env z = .Ok w → feval G O P n env b = .Ok w →
      __smtx_model_eval M (.eq (tr D S Γ b) (tr D S Γ z)) ≠ .Boolean false := by
    intro b z U w hb hz h1 h2 h3
    rw [eval_eq_term, (hev hb _ hE h2).2 M hw (hc n) hV, (hev hz _ hE h1).2 M hw (hc n) hV,
      Inox.Fresh.eval_eq_self] at h3
    cases h3
  cases h with
  | @div _ x y ha hb | @rem _ x y ha hb | @mod _ x y ha hb =>
    simp only [riskLit, tyE_eq hb, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [fevalA] at hst
    split at hst
    · rename_i vx hx
      split at hst
      · rename_i vy hy
        obtain ⟨i, rfl⟩ := hasV_int (hev ha _ hE hx).1
        obtain ⟨j, rfl⟩ := hasV_int (hev hb _ hE hy).1
        by_cases hj : j = 0
        · subst hj
          exact hdiv hb (.int 0) (by rw [fevalA]) hy hv
        · simp [arith_div, arith_rem, arith_mod, hj] at hst
      · exact ho y (by simp [operands]) ‹_›
      · cases hst
    · exact ho x (by simp [operands]) ‹_›
    · cases hst
  | @rDiv _ x y ha hb =>
    simp only [riskLit, tyE_eq hb, Option.some.injEq, Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [fevalA] at hst
    split at hst
    · rename_i vx hx
      split at hst
      · rename_i vy hy
        have hx' := (hev ha _ hE hx).1
        have hy' := (hev hb _ hE hy).1
        vd hx'
        vd hy'
        refine hdiv hb (.frac (n := 0) (d := 1) (by decide)) (w := litV .RealType 0) ?_ ?_ hv
        · rw [fevalA, real_eq (by decide)]
          simp [litV, ratOf]
        · rw [hy]
          simp [arith_div, real] at hst
          simp_all [litV]
      · exact ho y (by simp [operands]) ‹_›
      · cases hst
    · exact ho x (by simp [operands]) ‹_›
    · cases hst
  | bvDiv _ hb | bvRem _ hb | bvMod _ hb | sDiv _ hb | sRem _ hb | sMod _ hb =>
    simp [riskLit, tyE_eq hb] at ht
  | @sel _ a x d i j T hx ha =>
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
    simp only [riskLit, hx, Option.bind_some, hi, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at ht
    obtain ⟨rfl, rfl⟩ := ht
    rw [fevalA] at hst
    split at hst
    · rename_i w hw'
      obtain ⟨c', vs, d', i', fs', rfl, hc', hname, hvs⟩ := hasV_data (hev ha _ hE hw').1
      obtain ⟨hd', hi'⟩ := findCtor_spec hc'
      have hdd : d' = d := data_eq_of_name hS.data.nodup hd' hd hname
      subst hdd
      have hcf : findCtor D c = some (d', i, fs) := findCtor_of hS.data hd hi
      have h1 := (hev (.isCons hcf ha) (.BoolV (decide (c = c'))) hE
        (by rw [fevalA, hw'])).2 M hw (hc n) hV
      rw [hv] at h1
      have hcc : c = c' := by simpa [trV] using h1
      subst hcc
      rw [hcf] at hc'
      cases hc'
      cases P with
      | Program fns cs ss is eq _ =>
      obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 _ d' i _ hcf
      obtain ⟨v, hv⟩ := select_field_at hj (by simpa using hvs.length_eq)
      simp only [hlc] at hst
      rw [select_field_params hps, hv] at hst
      cases hst
    · exact ho a (by simp [operands]) ‹_›
    · cases hst
  | @assume _ p b _ hp _ =>
    have hb : b = .BooleanLiteral true ∧ t = tr D S Γ p ∧ b' = true := by
      unfold riskLit at ht
      split at ht
      all_goals simp_all
    obtain ⟨rfl, rfl, rfl⟩ := hb
    rw [fevalA] at hst
    split at hst
    · rename_i c hb
      have h1 := (hev hp (.BoolV c) hE (eval_bool_ok hb)).2 M hw (hc n) hV
      rw [hv] at h1
      have hb1 : c = true := by simpa [trV] using h1.symm
      subst hb1
      rw [dite_eq_left_of_eq_true (eq_true rfl), fevalA] at hst
      cases hst
    · exact bool_ns (ho _ (by simp [operands])) (fun v hv => (hev hp v hE hv).1) ‹_›
    · cases hst
  | @invoke _ s args hf hl hargs hpr =>
    simp only [riskLit, Option.map_eq_some_iff, Prod.mk.injEq] at ht
    obtain ⟨_, ht, rfl, rfl⟩ := ht
    rw [fevalA] at hst
    split at hst
    · rename_i vs hvs
      have hl' := ev_list hE args _ vs (by simpa using hl)
        (fun p hp => ev hO hty hS hPD hct (hargs p hp)) hvs
      obtain ⟨c, hb', hiff⟩ := failK_spec hO hty hS hP hBs _ s (findSig_spec hf).1 hw hc vs _
        hl'.1 (by simpa [trs_eq] using hl'.2 M hw (hc n) hV) (env_types env) ht
      rw [hv] at hb'
      cases hb'
      obtain ⟨m, v, hm⟩ := hiff.mp rfl
      have h1 := (Inox.FMono.fcall_mono_all hO (Int.le_max_left m n) _ _ _ _).ok hm
      have h2 := (Inox.FMono.fcall_mono_all hO (Int.le_max_right m n) _ _ _ _).stuck hst
      rw [h1] at h2
      cases h2
    · exact list_ns ho ‹_›
    · cases hst
  | @app _ f args As U s hs hf hl hargs =>
    simp only [riskLit, tyE_eq hf, Option.map_eq_some_iff, Prod.mk.injEq] at ht
    obtain ⟨sF, hsF, rfl, rfl⟩ := ht
    have hp := List.find?_some hsF
    simp only [Bool.and_eq_true] at hp
    rw [fevalA] at hst
    split at hst
    · rename_i w hw'
      split at hst
      · rename_i vs hvs
        have hwf := hev hf _ hE hw'
        have hl' := ev_list hE args _ vs hl
          (fun p hp => ev hO hty hS hPD hct (hargs p hp)) hvs
        have h1 := (hc 0).2.2 sF (List.mem_of_find?_eq_some hsF) hp.1 w vs
          (by rw [tysBeq_eq _ _ hp.2]; exact .cons hwf.1 hl'.1)
        rw [eval_spine _ _ _ rfl, List.map_cons, hwf.2 M hw (hc n) hV,
          show (trs D S Γ args).map (__smtx_model_eval M) = vs.map (trV D) by
            simpa [trs_eq] using hl'.2 M hw (hc n) hV] at hv
        rw [List.map_cons, hv] at h1
        have h2 : ¬ Fails G O P w vs := by simpa using h1
        unfold Fails at h2
        simp only [ne_eq, not_forall, Classical.not_not] at h2
        obtain ⟨m, a, hm⟩ := h2
        have h1 := (Inox.FMono.fapply_mono_all hO (Int.le_max_left m n) _ _).ok hm
        have h2 := (Inox.FMono.fapply_mono_all hO (Int.le_max_right m n) _ _).stuck hst
        rw [h1] at h2
        cases h2
      · exact list_ns (fun a ha => ho a (List.mem_cons_of_mem _ ha)) ‹_›
      · cases hst
    · exact ho f (by simp [operands]) ‹_›
    · cases hst
  | _ => simp [riskLit] at ht

omit [FunTyping] [FunCodes] in
theorem eval_pushAll_noVar : ∀ (M : SmtModel) (ks : List (native_String × SmtType))
    (ws : List SmtValue) (σ : List (native_String × SmtType × SmtValue)) {t : SmtTerm},
    noVarB t = true →
    __smtx_model_eval (setConsts (pushAll M ks ws) σ) t = __smtx_model_eval (setConsts M σ) t
  | _, [], _, _, _, _ => rfl
  | _, _ :: _, [], _, _, _ => rfl
  | M, (s, T) :: ks, w :: ws, σ, t, h => by
    rw [pushAll, eval_pushAll_noVar _ ks ws σ h, ← push_setConsts, eval_push_noVar _ _ _ _ _ h]

/-- The body of a quantifier whose term is true holds at terms of the sorts of its parameters. -/
theorem forall_true_at (hty : LogosTyping) (hS : SigOk D S) {Γ ps : List (Id × Ty)} {b : Expr}
    (hB : ∀ p ∈ ps, QBinder D S p.1 p.2) (hn : (ps.map Prod.fst).Nodup)
    (hb : HasTy D S (ps ++ Γ) b .BooleanType) {M : SmtModel} (hw : model_wf M)
    {us : List SmtTerm} (hus : paramsB (ptys D ps) us = true)
    (hv : noVarB (tr D S (ps ++ Γ) b) = true)
    (h : __smtx_model_eval M (tr D S Γ (.Forall (ps.map fun p => .Param p.1 p.2) b)) =
      .Boolean true) :
    __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) (tr D S (ps ++ Γ) b)) =
      .Boolean true := by
  obtain ⟨hσ, hts⟩ := params_of_paramsB hty hw hus
  have ht := typedAll_of_typed hts
  have hl : ps.length = (us.map (__smtx_model_eval M)).length := by
    simpa [length_ptys] using hts.length_eq
  rw [eval_subst hσ M _ (noBinder_tr hb), bindingValues_bindParams, bindValues_triples,
    ← eval_pushAll_noVar M (ptys D ps) (us.map (__smtx_model_eval M)) _ hv]
  have hb2 := eval_bounds hB hn M hl hb
  obtain ⟨c, hc⟩ := eval_bool hty (wf_bounds hw ht) (tr_typeof hS hb)
  change __smtx_model_eval (boundModels D M ps _) _ = _
  rw [hc] at hb2 ⊢
  cases c
  · exfalso
    simp only [tr, paramPairs_map] at h
    rw [eval_not_def, eval_exs_true ht (by rw [eval_not_def, hb2]; rfl)] at h
    cases h
  · rfl

/-- What the check says of the operations of the body of a quantifier at the terms `us` is so. -/
theorem risksOk_risk (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hF : FoData D) {B : List (Sig × Expr)}
    (hBs : ∀ q ∈ B, q.1 ∈ S ∧ HasBody G P q.1 q.2 ∧ HasTy D S q.1.params q.2 q.1.ret)
    {M : SmtModel} (hw : model_wf M) {C : List SmtTerm}
    (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {ps : List (Id × Ty)} {us : List SmtTerm}
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) {M' : SmtModel} (hw' : model_wf M')
    (hc : ∀ m, CallsOk G O P D S m M') (hV : VarsOk D Γ env M')
    (hs : ∀ t, noBinder t = true → __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) t) =
      __smtx_model_eval M' t) (n : Int) :
    RisksOk G O P D S n (riskE D S B ps us C K) Γ env := by
  intro Φ e T he h hΦ ho
  unfold riskE at h
  split at h
  swap
  · cases h
  next t b ht =>
  simp only [Bool.and_eq_true] at h
  have hK' : KSound M ((Φ.filter fun p => decide (infer D S Γ p.1 = some .bool)).map (fun p =>
      (substSmt (bindParams (ptys D ps) us) (tr D S Γ p.1), p.2)) ++ K) := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hq, hqt⟩ := List.mem_filter.mp hq
      have hqb := infer_sound hS.data hF S Γ q.1 .bool (of_decide_eq_true hqt)
      dsimp only
      rw [hs _ (noBinder_tr hqb)]
      exact (ev hO hty hS hP.data (call_ty' hO hty hS hP n) hqb env _ hE (hΦ q hq)).2 M' hw'
        (hc n) hV
    · exact hK p hp
  have h2 := entailedBy_sound hty (fun _ he => absurd he List.not_mem_nil) hw hC hK' h.2
  refine riskLit_spec hO hty hS hP hBs hE hw' hc hV he ht ?_ ho
  rw [← hs t h.1]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h2
    rw [eval_not_def] at h2
    generalize __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) t) = v at h2 ⊢
    cases v <;> simp [__smtx_model_eval_not, native_not] at h2 ⊢
    exact h2
  · simpa using h2

set_option linter.internalConstructors false in
/-- **The instances of a true quantifier whose body may get stuck, for any types.** An instance
that `stuckInst` accepts is true where the quantifier is, in the program or in the model. -/
theorem stuckInst_sound (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S)
    (hP : ProgTy G O D S P) (hpl : ProgPlain D P) {B : List (Sig × Expr)}
    (hBs : ∀ q ∈ B, q.1 ∈ S ∧ HasBody G P q.1 q.2 ∧ HasTy D S q.1.params q.2 q.1.ret)
    {Γ : List (Id × Ty)} {env : Env} (hE : EnvTy D Γ env) (hBd : EnvBd Γ env) {M : SmtModel}
    (hw : model_wf M) (hc : ∀ m, CallsOk G O P D S m M) (hV : VarsOk D Γ env M)
    {C : List SmtTerm} (hC : ∀ c ∈ C, __smtx_model_eval M c = SmtValue.Boolean true)
    {K : List (SmtTerm × Bool)} (hK : KSound M K) {p : Expr} (hp : Formula D S Γ p)
    (hR : qNoReal (tr D S Γ p) = true) {us : List SmtTerm} {ψ : SmtTerm}
    (h : stuckInst D S B Γ C K us ψ p = true) {n : Int}
    (hv : __smtx_model_eval M (tr D S Γ p) = .Boolean true ∨ PHolds G O P n env p) :
    __smtx_model_eval M ψ = .Boolean true := by
  have main : ∀ {ps : List (Id × Ty)} {b : Expr}, (∀ p ∈ ps, QBinder D S p.1 p.2) →
      (ps.map Prod.fst).Nodup → HasTy D S (ps ++ Γ) b .BooleanType →
      p = .Forall (ps.map fun p => .Param p.1 p.2) b → __smtx_model_eval M ψ = .Boolean true := by
    rintro ps b hB hn hb rfl
    simp only [stuckInst, paramPairs_map, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hus, hnv⟩, hψ⟩, hsafe⟩ := h
    have hφ : __smtx_model_eval M (substSmt (bindParams (ptys D ps) us)
        (tr D S (ps ++ Γ) b)) = .Boolean true := by
      rcases hv with hv | hv
      · exact forall_true_at hty hS hB hn hb hw hus hnv hv
      rcases Bool.or_eq_true_iff.mp hsafe with hs | hs
      · exact forall_true_at hty hS hB hn hb hw hus hnv
          (ev_formula hO hty hS hP.data hpl (fun m => call_ty' hO hty hS hP m) hp hR hE hBd hv
            (by simpa only [FSafe, paramPairs_map] using hs) hw hc hV)
      simp only [Bool.and_eq_true] at hs
      obtain ⟨hσ, hts⟩ := params_of_paramsB hty hw hus
      have hR1 := qNoReal_forall hR
      rw [paramPairs_map] at hR1
      obtain ⟨vs, hvs, hvt⟩ := values_of_typedAll hS.data M hB hR1 (typedAll_of_typed hts)
      have hvt1 := hvt.imp fun _ _ h => h.1
      obtain ⟨bs, hbs⟩ := bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
        (by simp [forall₂_length hvt])
      cases env with
      | Env tys vars =>
      have hEb := envTy_bounds hE hvt1 hbs
      have hBb := envBd_bounds hBd hvt1 hbs
      have hVb := varsOk_params hn hV hvt1 hbs
      obtain ⟨hwf', hcalls, -⟩ := bound_model' (G := G) (O := O) (P := P) hS
        (s := { name := "", params := ps, ret := .BooleanType })
        (fun p hp s' hs' => (hB p hp).fresh s' hs') hw (List.forall₂_map_right_iff.mpr hvt1)
      have hcM := fun m => hcalls m (hc m)
      have heval : ∀ t, noBinder t = true →
          __smtx_model_eval M (substSmt (bindParams (ptys D ps) us) t) =
            __smtx_model_eval (setConsts M (bindValues (ptys D ps) (vs.map (trV D)))) t :=
        fun t ht => by rw [eval_subst hσ M t ht, bindingValues_bindParams, hvs]
      have hns : ∀ m, feval G O P m (.Env tys (append_env bs vars)) b ≠ .Stuck := fun m =>
        noStuckP hO hty hS hP.data (call_ty' hO hty hS hP m) hb hs.2 _ hEb hBb
          (risksOk_risk hO hty hS hP (foData_of_check hs.1) hBs hw hC hK hEb hwf' hcM hVb heval m)
          fun _ hp => by cases hp
      rw [heval _ (noBinder_tr hb)]
      rcases Inox.FLocal.asmC_inv hO hv with ⟨e, -⟩ | ⟨-, h3⟩
      · cases e
      obtain ⟨m, hi⟩ := h3 vs (fun _ => (pht_bounds hO hS.data hP.data hpl hB vs _).2 hvt)
        fun _ _ ⟨m', hm'⟩ => by
          simp only [finstanceA, params_map_ids, hbs] at hm'
          exact hns m' hm'
      have ih := ev hO hty hS hP.data (call_ty' hO hty hS hP m) hb
      replace hi := Inox.FMono.ftinstance_bool hi
        (by simp only [finstanceA, params_map_ids, hbs]; exact bool_of_ev ih hEb)
      simp only [finstanceA, params_map_ids, hbs] at hi
      obtain ⟨_, hM⟩ := ih _ _ hEb hi
      rw [hM _ hwf' (hcM m) hVb]
      rfl
    rcases Bool.or_eq_true_iff.mp hψ with hψ | hψ
    · rw [← of_decide_eq_true hψ]
      exact hφ
    · refine entailedBy_sound hty (fun _ he => absurd he List.not_mem_nil) hw hC (fun q hq => ?_) hψ
      rw [List.mem_singleton.mp hq]
      exact hφ
  cases hp with
  | leaf hb => cases p <;> first | (cases h) | (cases hb)
  | @forall_ x T b hB hb => exact main (ps := [(x, T)]) (by simpa using hB) (by simp) hb rfl
  | foralls _ hB hn hb => exact main hB hn hb rfl

omit [FunTyping] [FunCodes] in
theorem mem_qForallsL : ∀ {es : List Expr} {p : Expr}, p ∈ qForallsL es → ∃ e ∈ es, p ∈ qForalls e
  | [], _, h => by simp [qForallsL] at h
  | e :: es, p, h => by
    simp only [qForallsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨e, .head _, h⟩
    · obtain ⟨e', he, h⟩ := mem_qForallsL h
      exact ⟨e', .tail _ he, h⟩

omit [FunTyping] [FunCodes] in
/-- The quantifiers that an expression of the fragment assumes are of it. -/
theorem formula_of_hasTy {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) :
    ∀ p ∈ qForalls e, Formula D S Γ p := by
  induction h with
  | not _ ih | assume _ _ _ ih => simpa only [qForalls] using ih
  | and _ ih | or _ ih =>
    intro p hp
    simp only [qForalls] at hp
    obtain ⟨e, he, hp⟩ := mem_qForallsL hp
    exact ih e he p hp
  | ite _ _ _ _ iha ihb =>
    intro p hp
    simp only [qForalls, List.mem_append] at hp
    exact hp.elim (iha p) (ihb p)
  | assumeAll hB hb _ _ _ ihb =>
    intro p hp
    simp only [qForalls, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact .forall_ hB hb
    · exact ihb p hp
  | assumeAlls h1 hB hn hb _ _ _ ihb =>
    intro p hp
    simp only [qForalls, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact .foralls (fun e => by simp [e] at h1) hB hn hb
    · exact ihb p hp
  | _ => intro p hp; simp [qForalls] at hp

/-- The quantifiers that an expression of the query assumes are of its fragment. -/
theorem formula_of_qForalls {Γ : List (Id × Ty)} {q q' : Expr} (h : QTy D S Γ q q') :
    ∀ p ∈ qForalls q, Formula D S Γ p := by
  induction h with
  | leaf h => exact formula_of_hasTy h
  | assume _ _ ih | not _ ih => simpa only [qForalls] using ih
  | assumeQ hq _ ih =>
    intro p hp
    simp only [qForalls, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hq
    · exact ih p hp
  | ite _ _ _ iha ihb =>
    intro p hp
    simp only [qForalls, List.mem_append] at hp
    exact hp.elim (iha p) (ihb p)
  | and hl _ ih | or hl _ ih =>
    intro p hp
    simp only [qForalls] at hp
    obtain ⟨e, he, hp⟩ := mem_qForallsL hp
    obtain ⟨e', he'⟩ := exists_zip_left hl he
    exact ih _ he' p hp

end Spec

end Inox.Bridge
