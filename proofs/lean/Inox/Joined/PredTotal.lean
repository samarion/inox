/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotPred
public import Inox.Rules.PredUnfold
public import Inox.Lowered.Total
public import Inox.Quant
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The predicates of the query that hold or fail

A predicate of the query whose body is a universal quantifier over integers and Booleans, whose body
has a Boolean value wherever the variables have values of their types (`predTotB`, `totalB`), holds or
fails at any arguments of the types of its parameters (`ptruth_total`): each instance of the quantifier
is true or false, with any fuel, so the quantifier holds where they are all true and fails where one is
false. This gives `PredTotal` of the predicates of the equations that the graph doesn't answer
(`predTotal_link`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Encoded (FunIn)

/-- The kind of the values of the integers and of the Booleans. -/
def primK : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | _ => none

/-- The variables of `ps` of the types of `primK`, at their kinds. -/
def primCtx (ps : List (Id × Ty)) : Id → Option (Expr × LK) := fun x =>
  match ps.lookup x with
  | some T => (primK T).map fun k => (.Variable x, k)
  | none => none

/-- Whether `body` is a universal quantifier over integers and Booleans whose body has a Boolean value
wherever the variables, those of the quantifier and the parameters `ps` of a predicate, have values of
their types (`totalB`). -/
def predTotB (ps : List (Id × Ty)) : Expr → Bool
  | .Forall qs b => (paramPairs qs).all (fun p => (primK p.2).isSome) &&
      totalB 1000 (primCtx (paramPairs qs ++ ps)) b .bool
  | _ => false

theorem paramPairs_map_eq : ∀ qs : List Param,
    (paramPairs qs).map (fun p => Param.Param p.1 p.2) = qs
  | [] => rfl
  | .Param x T :: qs => by simp [paramPairs, paramPairs_map_eq qs]

section
variable {D : List Data} {O : Oracle} {P : Program}

theorem primK_qprim {T : Ty} {k : LK} (hk : primK T = some k) : QPrimTy T := by
  cases T <;> simp only [primK, reduceCtorEq] at hk
  · exact .inl rfl
  · exact .inr (.inl rfl)

theorem primK_has [FunTyping] {T : Ty} {k : LK} (hk : primK T = some k) {v : Value} (h : HasV D v T)
    {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals} : Has K Cd k v := by
  cases T <;> simp only [primK, reduceCtorEq, Option.some.injEq] at hk <;> subst hk <;>
    cases v <;> simp only [HasV] at h <;> first | exact .int _ | exact .bool _

theorem hasV_of_prim [FunTyping] (hO : O.Sound) {T : Ty} {k : LK} (hk : primK T = some k) {v : Value}
    {env : Env} (h : O.has_type P env v T = true) : HasV D v T := by
  cases T <;> simp only [primK, reduceCtorEq] at hk <;>
    (rw [hO.has_type _ _ _ _ (by wf_leaf)] at h; cases v <;> simp_all [HasV])

/-- Where the variables of `ps` have values of their types, those of `primCtx` have values of their
kinds. -/
theorem envHas_prim [FunTyping] {ps : List (Id × Ty)} {env : Env} (hE : EnvTy D ps env) (hB : EnvBd ps env)
    {K : Id → List Ty → Option (Id × List LK)} {Cd : Vals} : EnvHas K Cd (primCtx ps) env := by
  intro x y k h
  simp only [primCtx] at h
  split at h
  · next T hT =>
    obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.mp h
    cases e
    obtain ⟨v, hv⟩ := hB x T hT
    exact ⟨v, hv, primK_has hk' (hE x T hT v hv)⟩
  · cases h

/-- The typing of values of parameters of the types of `primK` is well-founded, and holds exactly of
the values of these types. -/
theorem pht_prim [FunTyping] (hO : O.Sound) : ∀ {qs : List (Id × Ty)}, (∀ p ∈ qs, (primK p.2).isSome = true) →
    ∀ (env : Env) (vs : List Value),
    O.WF (.params_have_types P env vs (qs.map fun p => Param.Param p.1 p.2)) ∧
    (O.params_have_types P env vs (qs.map fun p => Param.Param p.1 p.2) = true ↔
      List.Forall₂ (fun u p => HasV D u p.2) vs qs)
  | [], _, env, [] => ⟨by wf_leaf, by simp (disch := wf_leaf) [hO.params_have_types]⟩
  | [], _, env, _ :: _ => ⟨by wf_leaf, by simp (disch := wf_leaf) [hO.params_have_types]⟩
  | _ :: _, _, env, [] => ⟨by wf_leaf, by simp (disch := wf_leaf) [hO.params_have_types]⟩
  | (x, T) :: qs, hq, env, v :: vs => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (hq (x, T) List.mem_cons_self)
    have hT := primK_qprim hk
    have ih := fun env => pht_prim hO (qs := qs) (fun p hp => hq p (List.mem_cons_of_mem _ hp)) env vs
    have hw : O.WF (.params_have_types P env (v :: vs)
        (((x, T) :: qs).map fun p => Param.Param p.1 p.2)) :=
      wf_params_cons (hO.det_answer (has_type_wf_prim hT v)) fun _ => (ih _).1
    refine ⟨hw, ?_⟩
    simp only [List.map_cons] at hw ⊢
    have e : O.params_have_types P env (v :: vs) (.Param x T :: qs.map fun p => Param.Param p.1 p.2) =
        (O.has_type P env v T &&
          O.params_have_types P (env_bind env x v) vs (qs.map fun p => Param.Param p.1 p.2)) := by
      rw [hO.params_have_types _ _ _ _ hw]
    rw [e, Bool.and_eq_true, (ih _).2, List.forall₂_cons]
    exact and_congr ⟨hasV_of_prim hO hk, fun h => has_type_of_hasV_prim hO hT h _⟩ Iff.rfl

variable {G : Graph}

/-- **A quantifier of `predTotB` holds or fails**, with any fuel, where the parameters of the predicate
have values of their types. -/
theorem ftruth_predTot [FunTyping] (hO : O.Sound) (hT : O.TypingDet) {ps : List (Id × Ty)} {body : Expr}
    (hb : predTotB ps body = true) {env : Env} (hE : EnvTy D ps env) (hB : EnvBd ps env) (n : Int) :
    ∃ c, ftruth G O P n env body = .Ok c := by
  cases body <;> simp only [predTotB, Bool.false_eq_true] at hb
  rename_i qs b
  obtain ⟨qs, rfl⟩ : ∃ qs', qs = qs'.map fun p => Param.Param p.1 p.2 :=
    ⟨paramPairs qs, (paramPairs_map_eq qs).symm⟩
  rw [paramPairs_map, Bool.and_eq_true, List.all_eq_true] at hb
  obtain ⟨hq, hb⟩ := hb
  have hK := totalB_sound hb
  cases env with
  | Env tys vars =>
  -- each instance at values of the types of the parameters is true or false
  have inst : ∀ vs, List.Forall₂ (fun u p => HasV D u p.2) vs qs → ∀ m, ∃ c,
      ftinstanceA (asmC G O P) G O P m (.Env tys vars) (qs.map fun p => Param.Param p.1 p.2) vs b =
        .Ok c := by
    intro vs hvs m
    obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok (ids := qs.map Prod.fst) (vs := vs)
      (by simp [forall₂_length hvs])
    have hE' := envTy_bounds hE hvs hbs
    have hB' := envBd_bounds hB hvs hbs
    obtain ⟨v, hv, hk⟩ := total_ok (A := asmC G O P) (G := G) (P := P) hO
      (envHas_prim (K := fun _ _ => none) (Cd := ⟨fun _ _ => False, fun _ => True⟩) hE' hB') hK m
    cases hk with
    | bool c =>
    have hpf : Inox.FMono.propForm b = false := by
      cases hp : Inox.FMono.propForm b
      · rfl
      · rw [Inox.FMono.feval_propForm hp] at hv; cases hv
    refine ⟨c, ?_⟩
    simp only [ftinstanceA, params_map_ids, hbs]
    rw [Inox.FMono.ftruthA_leaf _ _ _ _ _ _ hpf, hv]
    rfl
  have hpht := fun env vs => pht_prim (P := P) (D := D) hO hq env vs
  have hwfc : ∀ env vs, O.WFC (.params_have_types P env vs (qs.map fun p => Param.Param p.1 p.2)) :=
    fun env vs => ⟨_, hT.detC_of_det (hO.det_answer (hpht env vs).1)⟩
  have hA : ∃ c, asmC G O P (.Env tys vars) (qs.map fun p => Param.Param p.1 p.2) b = some c := by
    by_cases hf : ∃ vs, List.Forall₂ (fun u p => HasV D u p.2) vs qs ∧ ∃ m,
        ftinstanceA (asmC G O P) G O P m (.Env tys vars) (qs.map fun p => Param.Param p.1 p.2) vs b =
          .Ok false
    · obtain ⟨vs, hvs, m, hm⟩ := hf
      exact ⟨false, (Inox.FLocal.asmC_false_iff hO).mpr
        ⟨vs, hwfc _ vs, ((hpht _ vs).2).mpr hvs, m, hm⟩⟩
    · refine ⟨true, (Inox.FLocal.asmC_true_iff hO).mpr fun vs hw _ => ?_⟩
      have hvs := ((hpht _ vs).2).mp (hw (hwfc _ vs))
      obtain ⟨c, hc⟩ := inst vs hvs 0
      cases c
      · exact absurd ⟨vs, hvs, 0, hc⟩ hf
      · exact ⟨0, hc⟩
  obtain ⟨c, hc⟩ := hA
  exact ⟨c, by rw [ftruthA, hc]⟩

/-- **A predicate whose body is of `predTotB` holds or fails** at arguments of the types of its
parameters, where the graph doesn't answer it. -/
theorem ptruth_total [FunTyping] (hO : O.Sound) (hT : O.TypingDet) {g : Id} {ps : List (Id × Ty)} {body : Expr}
    (hG : G g = none) (hF : FunIn g [] (ps.map Prod.fst) body P) (hb : predTotB ps body = true)
    {vs : List Value} (hvs : List.Forall₂ (HasV D) vs (ps.map Prod.snd)) :
    ∃ n c, ptruth G O P n g [] vs = .Ok c := by
  have hus : List.Forall₂ (fun u p => HasV D u p.2) vs ps := List.forall₂_map_right_iff.mp hvs
  obtain ⟨bs, hbs⟩ := Inox.Bridge.bind_all_ok (ids := ps.map Prod.fst) (vs := vs)
    (by simp [forall₂_length hus])
  have hp : Inox.FMono.propForm body = true := by
    cases body <;> simp only [predTotB, Bool.false_eq_true] at hb; rfl
  have hE : EnvTy D ps (.Env [] bs) := by
    have h := envTy_bounds (Γ := []) (tys := []) (vars := []) (fun x T h => by simp at h) hus hbs
    rwa [List.append_nil, append_env_nil] at h
  have hB : EnvBd ps (.Env [] bs) := by
    have h := envBd_bounds (Γ := []) (tys := []) (vars := []) (fun x T h => by simp at h) hus hbs
    rwa [List.append_nil, append_env_nil] at h
  obtain ⟨c, hc⟩ := ftruth_predTot (G := G) (P := P) hO hT hb hE hB 0
  refine ⟨1, c, ?_⟩
  unfold ptruth
  rw [fcall_fun hG hF (by decide) _ _ hbs, Inox.FMono.feval_propForm hp]
  simp only [Inox.FMono.leafT, show ¬ (1 : Int) ≤ 0 by decide, ite_false, hp, ite_true]
  rw [Inox.FLocal.ftruth_capture Inox.FLocal.asmC_local]
  exact hc

/-- The predicates of `S` that `tot` marks hold or fail at arguments of their types, where the graph
doesn't answer them and their bodies are of `predTotB`. -/
theorem predTotal_of [FunTyping] (hO : O.Sound) (hT : O.TypingDet) {S : List Sig} {tot : Id → Bool}
    (h : ∀ s ∈ S, s.prop = true → tot s.name = true → G s.name = none ∧
      ∃ body, FunIn s.name [] (s.params.map Prod.fst) body P ∧ predTotB s.params body = true) :
    Inox.Rules.PredTotal G O P D S tot := by
  intro s hs hp ht vs hvs
  obtain ⟨hG, body, hF, hb⟩ := h s hs hp ht
  exact ptruth_total hO hT hG hF hb hvs

end

/-- The predicates of the equations of `r` that `ans` doesn't name, without refinements of their
results, whose bodies are of `predTotB`. -/
def predTot (r : TermSteps) (ans : List Id) (g : Id) : Bool :=
  !ans.contains g && r.equations.any fun e =>
    (sigOf e).name == g && e.refs.isEmpty && predTotB (sigOf e).params (bodyOf e)

/-- **The predicates of `predTot` of the query hold or fail** at arguments of their types, where the
graph answers no function of an equation but those of `ans`. -/
theorem predTotal_link [FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}
    (hO : O.Sound) (hT : O.TypingDet) (hsrc : sourceCheck r = true) {G : Graph} {ans : List Id}
    (hG : ∀ e ∈ r.equations, ans.contains (sigOf e).name = false → G (sigOf e).name = none) :
    Inox.Rules.PredTotal G O (linkProgram R r L) (dataOf r) (sigsR r) (predTot r ans) := by
  simp only [sourceCheck, Bool.and_eq_true] at hsrc
  have hS := sigOk_of_check (dataOk_of_check hsrc.1.1.1.1) (foData_of_check hsrc.1.1.1.1)
    hsrc.1.1.1.2
  refine predTotal_of hO hT fun s hs _ ht => ?_
  simp only [predTot, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq,
    List.isEmpty_iff] at ht
  obtain ⟨hna, e, he, ⟨⟨hn, hr⟩, hb⟩⟩ := ht
  have hsig : sigOf e ∈ sigsR r := List.mem_append_left _ (List.mem_map_of_mem he)
  obtain rfl : sigOf e = s := by
    have hnd := hS.nodup
    exact (List.inj_on_of_nodup_map hnd hsig hs hn)
  refine ⟨hG e he hna, bodyOf e, ?_, hb⟩
  have hrefs : Inox.Bridge.refsOf e = [] := by simp [Inox.Bridge.refsOf, hr]
  refine ⟨(sigOf e).params.map Prod.snd, (sigOf e).ret, ?_⟩
  have hnd' : ((sigsOf r.equations).map Sig.name).Nodup := by
    have hnd := hS.nodup
    rw [show sigsR r = sigsOf r.equations ++ freeSigs r from rfl, List.map_append] at hnd
    exact (List.nodup_append.mp hnd).1
  have h := lookup_fun_append_left (freeDefs (freeSigs r) (freeBodies R r L))
    (lookup_funOf hnd' e he)
  simpa only [funOf, hrefs, wrapRefs] using h

end Inox.Joined
