/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FnArgs
public import Inox.Joined.LamHasType
public import Inox.TypedTerms.FnTypes
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Inox types the closures of lambdas of integers and Booleans

Under total functions, a closure is of a type of function values only if its applications have
values. Those of a lambda whose parameters and whose result are integers and Booleans have one where
its body is of the expressions that `tk` reads, which only call functions of such bodies
(`typed_lam`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy)
open Inox.TypedTerms (lookup_append_ok)

/-- The kinds of the types of integers and Booleans, position by position. -/
def skTys (Ts : List Ty) : Option (List SK) := Ts.mapM skOf

theorem skOf_spec {T : Ty} {k : SK} (h : skOf T = some k) :
    T = .IntegerType ∧ k = .int ∨ T = .BooleanType ∧ k = .bool := by
  unfold skOf at h
  split at h <;> cases h
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- Values of the types of integers and Booleans are of their kinds. -/
theorem hasL_of_types {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty} {ks : List SK}
    {vs : List Value}, Ts.map skOf = ks.map some → List.Forall₂ (OfTy cs ss) Ts vs → SK.hasL ks vs
  | [], [], _, _, h => by cases h; trivial
  | T :: Ts, k :: ks, _, h, .cons hv hvs => by
    simp only [List.map_cons, List.cons.injEq] at h
    refine ⟨?_, hasL_of_types h.2 hvs⟩
    rcases skOf_spec h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases hv <;> exact ⟨_, rfl⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h

/-- The variables of an environment over another one: the parameters, over the variables that they
don't hide. -/
theorem envK_append {params : List Id} {ks : List SK} {bs vars : List Binding}
    {vs : List Value} {Γ : List (Id × SK)} {tys : List TypeBinding}
    (hb : bind_all params vs = .Ok bs) (hl : params.length = ks.length)
    (h1 : EnvK (params.zip ks) (.Env tys bs)) (h2 : EnvK Γ (.Env tys vars)) :
    EnvK (params.zip ks ++ Γ) (.Env tys (append_env bs vars)) := by
  intro x k hx
  rw [List.lookup_append] at hx
  cases h : (params.zip ks).lookup x with
  | some k' =>
    rw [h] at hx
    simp only [Option.some_or, Option.some.injEq] at hx
    subst hx
    obtain ⟨v, hv, hk⟩ := h1 x k' h
    exact ⟨v, lookup_append_ok hv, hk⟩
  | none =>
    rw [h, Option.none_or] at hx
    obtain ⟨v, hv, hk⟩ := h2 x k hx
    refine ⟨v, ?_, hk⟩
    have hn : x ∉ params := by
      intro hm
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      have : (params[i], ks[i]'(hl ▸ hi)) ∈ params.zip ks := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hi, hl ▸ hi], by simp⟩
      have := List.lookup_eq_none_iff.mp h _ this
      simp at this
    exact (lookup_append_not hb hn).trans hv
where
  lookup_append_not {x : Id} {vars : List Binding} : ∀ {params : List Id} {vs : List Value}
      {bs : List Binding}, bind_all params vs = .Ok bs → x ∉ params →
      lookup_var (append_env bs vars) x = lookup_var vars x
    | [], [], _, h, _ => by simp [bind_all] at h; subst h; simp [append_env]
    | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [bind_all] at h
    | y :: ys, v :: vs, _, h, hn => by
      simp only [List.mem_cons, not_or] at hn
      simp only [bind_all] at h
      split at h <;> cases h
      next bs' hb =>
      rw [append_env, lookup_var]
      simp only [hn.1, dite_false]
      exact lookup_append_not hb hn.2

theorem ofTys_of_tcvl {O : Oracle} {P : Program} : ∀ {Ts : List Ty} {vs : List Value},
    (∀ T ∈ Ts, T = .IntegerType ∨ T = .BooleanType) → TCVL O P Ts vs →
    List.Forall₂ (OfTy (pCs P) (pSs P)) Ts vs
  | [], _, _, h => by cases h; exact .nil
  | _ :: _, _, hp, h => by
    cases h with
    | cons h hs =>
      refine .cons (ofTy_of_tcv (A := .admitted O P) ?_) (ofTys_of_tcvl (fun T hT => hp T (.tail _ hT)) hs)
      rcases hp _ (.head _) with rfl | rfl <;> exact h

/-- The closure of a lambda that type checks, whose parameters and whose result are integers and
Booleans, is of the type of its values as Inox types it, where its body is of the expressions that `tk`
reads and what it captures is of the kinds `Γ`. -/
theorem typed_lam {O : Oracle} (hO : O.Sound) {P : Program} [KeepsAdmitted O P] (hTW : O.TypingWF P) {Ts : List Ty}
    {U : Ty} {ps : List Param} {b : Expr} {e : Env}
    (h : TCV O P (.FunctionType Ts U) (.ClosureV ps b e)) {ks : List SK} {k : SK}
    (hTs : Ts.map skOf = ks.map some) (hU : skOf U = some k) {fk : GFK}
    (hfk : fkOk false P fk = true) {Γ : List (Id × SK)} (hΓ : EnvK Γ e)
    (hps : (param_ids ps).length = ks.length) {n : Nat}
    (hb : tk false fk ((param_ids ps).zip ks ++ Γ) b = some (k, n)) (E : List Binding) :
    O.has_type P (.Env [] E) (.ClosureV ps b e) (.FunctionType Ts U) = true := by
  have hprim : ∀ T ∈ Ts, T = .IntegerType ∨ T = .BooleanType := fun T hT => by
    have : skOf T ∈ ks.map some := hTs ▸ List.mem_map_of_mem hT
    obtain ⟨k', -, hk'⟩ := List.mem_map.mp this
    rcases skOf_spec hk'.symm with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  have hE1 : erase_all Ts = Ts := by
    clear hTs h
    induction Ts with
    | nil => rfl
    | cons T Ts ih =>
      rw [erase_all, ih fun T h => hprim T (.tail _ h)]
      rcases hprim T (.head _) with rfl | rfl <;> rfl
  have hU' : U = .IntegerType ∨ U = .BooleanType := by
    rcases skOf_spec hU with ⟨h, -⟩ | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
  have htT : ∀ T ∈ Ts, tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) T = true := fun T hT => by
    rcases hprim T hT with rfl | rfl <;> simp [tcvTy]
  have hV : ∀ (E : List Binding) vs, openAns O (.have_types P (.Env [] E) vs Ts) = true →
      TCVL O P Ts vs := fun E vs hv => by
    have : TCVLA (.admitted O P) P (erase_all (Intended.resolveA [] Ts)) vs := tcvl_of_types hTW (fun x _ T hm hs =>
      tcv_of_typed (A := .admitted O P) hO hTW x [] T E (by
        rw [QEquiv.resolveT_nil]
        have := htT T hm
        rcases hprim T hm with rfl | rfl <;> exact this) (open_type hTW hs)) hv
    rwa [QEquiv.resolveA_nil, hE1] at this
  have hcg : O.DetC QEquiv.SQ (.congruent P (.ClosureV ps b e)) true :=
    congruent_ib hO hTW (fun T hT => by rcases hprim T hT with rfl | rfl <;> rfl)
      (tcv_params hO.toSoundRest h) fun qa hqa vs fuel r ha hv => by
        have hr := resAll_tcv hO h (hV [] vs (openAns_of hqa (hqa.2 _ _ (hTW.true_detC _
          (by simp [Question.IsExt]) hv)))) qa hqa fuel r ha
        have hv := ofTy_of_tcv (A := .admitted O _) (T := U) (by rcases hU' with rfl | rfl <;> exact hr)
        rcases hU' with rfl | rfl <;> cases hv
        · exact .inl ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
  refine hTW.detC _ _ (typed_of_tcv_fun hO hTW (tcvTys_all.mpr htT) hE1
    (by rcases hU' with rfl | rfl <;> rfl) E h (fun r hr => ?_) ?_
    (congruent_of_congTy hO hTW h (tcvTys_all.mpr htT) hE1
      (congTys_iff.2 fun T hT => by rcases hprim T hT with rfl | rfl <;> simp [congTy, foTy])
      (by rcases hU' with rfl | rfl <;> simp [congTy, foTy])))
  · have hv := ofTy_of_tcv (A := .admitted O _) (T := U) (by rcases hU' with rfl | rfl <;> exact hr)
    refine hTW.true_detC _ (by simp [Question.IsExt]) ?_
    refine (has_type_prim hO hTW (by rcases hU' with rfl | rfl <;> simp)).mpr ?_
    rcases hU' with rfl | rfl <;> cases hv <;> rfl
  · refine hTW.step fun qa hqa => ?_
    have key : ∀ vs, qa (.have_types P (.Env [] E) vs Ts) = false ∨
        ∃ (fuel : Int) (r : Value), apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r := ?_
    · obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      cases ft with
      | PartialFunctions => simp only [Oracle.rhsWith]
      | TotalFunctions =>
        simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        exact key
    intro vs
    cases hv : qa (.have_types P (.Env [] E) vs Ts)
    · exact .inl rfl
    refine .inr ?_
    have hvs : TCVL O P Ts vs := hV E vs (openAns_of hqa hv)
    have hof : List.Forall₂ (OfTy (pCs P) (pSs P)) Ts vs := by
      exact ofTys_of_tcvl hprim hvs
    have hks := hasL_of_types hTs hof
    obtain ⟨bs, hbs, hE'⟩ := envK_bind_all (params := param_ids ps) hks hps
    obtain ⟨tys, vars⟩ := e
    obtain ⟨r, hr, -⟩ := tk_total hO hfk hb
      (envK_append hbs hps (hE' tys) hΓ)
    have hr := Inox.Truth.feval_sound_guarded_with hO hTW hqa hr
    refine ⟨n + 1, r, ?_⟩
    have h1 : ¬ (n : Int) + 1 ≤ 0 := by omega
    rw [apply_with]
    simp only [h1, dite_false, hbs, Int.add_sub_cancel]
    simpa using hr

end Inox.Joined
