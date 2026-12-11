/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Steps.Quant

/-!
# Steps that drop some parameters of a quantifier

Inox's simplifier drops the parameters of a quantifier that its body doesn't read and whose types
have values, as the rule `drop-variables` or `unused`: `Drop.dropCheck` takes the steps that drop
them all, and `dropSome` those that keep some, one parameter at a time (`drop1_sound`). The
parameters are of the types of `FoTy.foPs` of the sorts of the program, whose typing doesn't
read the variables, so an instance of the result is one of the source where the dropped parameter has
any value of its type, and the body has the same value there, as it doesn't read it.

A quantifier of the body `true` is `true` (`trueBody`), whatever its parameters.
-/

namespace Inox.Steps.DropPart

open Inox.Semantics Inox.Simplified Inox.Lowered Inox.Steps.Drop Inox.Merged Inox.Steps.Quant Inox.Steps.FoTy

/-- `ps` without its first parameter named `z`: the parameters before it, its type and those
after it. -/
def split1 : List Param → Id → Option (List Param × Ty × List Param)
  | [], _ => none
  | .Param y U :: ps, z =>
    if y = z then some ([], U, ps)
    else (split1 ps z).map fun r => (.Param y U :: r.1, r.2.1, r.2.2)

theorem split1_eq : ∀ {ps : List Param} {z : Id} {pre : List Param} {U : Ty} {post : List Param},
    split1 ps z = some (pre, U, post) → ps = pre ++ .Param z U :: post
  | [], _, _, _, _, h => by simp [split1] at h
  | .Param y U' :: ps, z, pre, U, post, h => by
    unfold split1 at h
    split at h
    · next hy =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      subst hy
      rfl
    · cases hs : split1 ps z with
      | none => simp [hs] at h
      | some r =>
        obtain ⟨pre', U'', post'⟩ := r
        simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [split1_eq hs]
        rfl

theorem foPs_left {G : List Id} : ∀ (ps qs : List Param), foPs G (ps ++ qs) = true →
    foPs G ps = true
  | [], _, _ => rfl
  | .Param _ _ :: ps, qs, h => by
    simp only [List.cons_append, foPs, Bool.and_eq_true] at h
    simp only [foPs, h.1, foPs_left ps qs h.2, Bool.and_self]

theorem foPs_right {G : List Id} : ∀ (ps qs : List Param), foPs G (ps ++ qs) = true →
    foPs G qs = true
  | [], _, h => h
  | .Param _ _ :: ps, qs, h => by
    simp only [List.cons_append, foPs, Bool.and_eq_true] at h
    exact foPs_right ps qs h.2

/-- Parameters `ps` without those named in `zs`, one at a time, where each dropped parameter has
values and isn't read by `b`, and the parameters are of `foPs`. -/
def dropNames (S : Sig) (b : Expr) : List Id → List Param → Option (List Param)
  | [], ps => some ps
  | z :: zs, ps =>
    match split1 ps z with
    | some (pre, U, post) =>
      if foPs S.G ps && inh S [.Param z U] && avoids [z] b then dropNames S b zs (pre ++ post)
      else none
    | none => none

/-- Drops the parameters of the quantifier `t` that `t'` doesn't have. -/
def dropSome (S : Sig) (_ : List Fact) (t t' : Expr) : Bool :=
  match t, t' with
  | .Forall ps b, .Forall ps' b' =>
    exprEq 1000 b b' &&
      ((dropNames S b ((param_ids ps).filter fun y => !(param_ids ps').contains y) ps).any
        fun qs => exprEq 1000 (.Forall qs b) t')
  | _, _ => false

/-- `trueBody`: a quantifier of the body `true` is `true`. -/
def trueBody (_ : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .Forall _ (.BooleanLiteral true) => exprEq 1000 (.BooleanLiteral true) t'
  | _ => false

section
variable {O : Oracle} {P : Program} {G : List Id} {S : Sig}

/-- The quantifier without a parameter that its body doesn't read, of a type with values. -/
theorem drop1_sound (hO : O.Sound) (hG : GoodSorts G P) {pre post : List Param} {z : Id} {U : Ty} {b : Expr}
    (hs : foPs G (pre ++ .Param z U :: post) = true) (hin : ∀ E, ∃ ws, O.params_have_types P E ws [.Param z U] = true)
    (hav : avoids [z] b = true) {fuel : Int} {env : Env} {r : Bool}
    (ht : ftruth noGraph O P fuel env (.Forall (pre ++ .Param z U :: post) b) = .Ok r) :
    ∃ m, ftruth noGraph O P m env (.Forall (pre ++ post) b) = .Ok r := by
  refine ⟨0, ?_⟩
  rw [Inox.FMono.ftruth_forall] at ht ⊢
  cases env with
  | Env tys vars =>
  have hpre := foPs_left _ _ hs
  have hzp := foPs_right _ _ hs
  have hpost : foPs G post = true := by
    simp only [foPs, Bool.and_eq_true] at hzp; exact hzp.2
  have hpp := foPs_append pre post hpre hpost
  obtain ⟨hwo, hcase⟩ := Inox.FMono.asmC_inv hO ht
  have hwm : ∀ us, O.WF (.params_have_types P (.Env tys vars) us (pre ++ post)) :=
    fun us => foPs_wf (O := O) hG _ hpp _ us
  -- the typing of the source and of the result, at values split after those of `pre`
  have htys : ∀ us1 w us2, us1.length = pre.length →
      O.params_have_types P (.Env tys vars) (us1 ++ w :: us2) (pre ++ .Param z U :: post) =
        (O.params_have_types P (.Env tys vars) us1 pre &&
          (O.has_type P (.Env tys vars) w U &&
            O.params_have_types P (.Env tys vars) us2 post)) := by
    intro us1 w us2 hl
    rw [pht_append hO hG pre _ hpre hzp _ (.Env tys vars) rfl us1 (w :: us2) hl,
      pht_cons hO (foPs_wf (O := O) hG _ hzp _ _),
      foPs_ext hO hG post hpost (env_bind (.Env tys vars) z w) (.Env tys vars) rfl us2]
  have htyr : ∀ us1 us2, us1.length = pre.length →
      O.params_have_types P (.Env tys vars) (us1 ++ us2) (pre ++ post) =
        (O.params_have_types P (.Env tys vars) us1 pre &&
          O.params_have_types P (.Env tys vars) us2 post) :=
    fun us1 us2 hl => pht_append hO hG pre post hpre hpost _ _ rfl us1 us2 hl
  -- the instances, where `b` doesn't read `z`
  have hinst : ∀ us1 w us2 m c, us1.length = pre.length → us2.length = post.length →
      ftinstance noGraph O P m (.Env tys vars) (pre ++ .Param z U :: post) (us1 ++ w :: us2) b =
        .Ok c →
      ftinstance noGraph O P m (.Env tys vars) (pre ++ post) (us1 ++ us2) b = .Ok c := by
    intro us1 w us2 m c hl1 hl2 hi
    obtain ⟨B1, hB1⟩ := bind_of_length (param_ids pre) us1 (by rw [param_ids_length]; exact hl1)
    obtain ⟨B2, hB2⟩ := bind_of_length (param_ids post) us2 (by rw [param_ids_length]; exact hl2)
    have hz : bind_all (param_ids (.Param z U :: post)) (w :: us2) = .Ok (.Binding z w :: B2) := by
      simp [param_ids, bind_all, hB2]
    have hs1 := bind_all_append hB1 hz
    have hs2 := bind_all_append hB1 hB2
    rw [← param_ids_append] at hs1 hs2
    simp only [ftinstanceA, hs1] at hi
    simp only [ftinstanceA, hs2]
    rw [append_env_append] at hi ⊢
    have hag : ∀ y, y ∉ [z] → lookup_var (append_env B1 (append_env (.Binding z w :: B2) vars)) y =
        lookup_var (append_env B1 (append_env B2 vars)) y := by
      intro y hy
      have hyz : y ≠ z := by simpa using hy
      exact lookup_append_skip y z w _ hyz B1
    rw [ftruth_avoids hag hav] at hi
    exact hi
  have hw1 : ∃ w, O.has_type P (.Env tys vars) w U = true := by
    obtain ⟨ws, hws⟩ := hin (.Env tys vars)
    have hl := params_length hO hws
    rcases ws with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp at hl
    refine ⟨w, ?_⟩
    rw [pht_cons hO (foPs_wf (O := O) hG _ (by simp only [foPs, Bool.and_eq_true] at hzp; simp [foPs, hzp.1]) _ _),
      pht_nil hO] at hws
    simpa using hws
  rcases hcase with ⟨rfl, us, hus, m, hm⟩ | ⟨rfl, hall⟩
  · have hl := params_length hO hus
    simp only [List.length_append, List.length_cons] at hl
    rw [← List.take_append_drop pre.length us] at hus hm
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    cases hd : us.drop pre.length with
    | nil =>
      have := congrArg List.length hd
      rw [List.length_drop] at this
      simp at this; omega
    | cons w us2 =>
      rw [hd] at hus hm
      have hl2 : us2.length = post.length := by
        have := congrArg List.length hd
        rw [List.length_drop] at this
        simp at this; omega
      rw [htys _ _ _ hl1] at hus
      simp only [Bool.and_eq_true] at hus
      refine (Inox.FMono.asmC_false_iff hO).2 ⟨hwm, us.take pre.length ++ us2, ?_, m,
        hinst _ _ _ m false hl1 hl2 hm⟩
      rw [htyr _ _ hl1, hus.1, hus.2.2, Bool.and_self]
  · refine (Inox.FMono.asmC_true_iff hO).2 ⟨hwm, fun us hus => ?_⟩
    have hl := params_length hO hus
    simp only [List.length_append] at hl
    rw [← List.take_append_drop pre.length us] at hus ⊢
    have hl1 : (us.take pre.length).length = pre.length := by rw [List.length_take]; omega
    have hl2 : (us.drop pre.length).length = post.length := by rw [List.length_drop]; omega
    rw [htyr _ _ hl1, Bool.and_eq_true] at hus
    obtain ⟨w, hw⟩ := hw1
    obtain ⟨m, hm⟩ := hall (us.take pre.length ++ w :: us.drop pre.length)
      (by rw [htys _ _ _ hl1, hus.1, hw, hus.2]; rfl)
    exact ⟨m, hinst _ _ _ m true hl1 hl2 hm⟩

theorem dropNames_sound (hO : O.Sound) (hS : S.Good P) {b : Expr} :
    ∀ (zs : List Id) (ps qs : List Param), dropNames S b zs ps = some qs → ∀ (fuel : Int) (env : Env) (r : Bool),
      ftruth noGraph O P fuel env (.Forall ps b) = .Ok r →
        ∃ m, ftruth noGraph O P m env (.Forall qs b) = .Ok r
  | [], ps, qs, h, fuel, _, _, ht => by
    simp only [dropNames, Option.some.injEq] at h
    subst h
    exact ⟨fuel, ht⟩
  | z :: zs, ps, qs, h, fuel, env, r, ht => by
    unfold dropNames at h
    split at h
    · next pre U post hsp =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨⟨hs, hin⟩, hav⟩ := hc
        have he := split1_eq hsp
        rw [he] at ht hs
        obtain ⟨m, hm⟩ := drop1_sound hO hS.2 hs (inh_vals hO hS _ hin) hav ht
        exact dropNames_sound hO hS zs _ qs h m env r hm
      · cases h
    · cases h

end

theorem dropSome_sound {O : Oracle} {P : Program} {S : Sig} (hO : O.Sound)
    (hS : S.Good P) {Fs : List Fact} {t t' : Expr} (h : dropSome S Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold dropSome at h
  split at h
  · next ps b ps' b' =>
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, hd⟩ := h
    obtain ⟨qs, hqs, he⟩ := any_some hd
    obtain ⟨m, hm⟩ := dropNames_sound hO hS _ ps qs hqs fuel env r ht
    exact ⟨m, by rw [← exprEq_eq _ _ _ he]; exact hm⟩
  · cases h

theorem trueBody_sound {O : Oracle} {P : Program} (hO : O.Sound) {Fs : List Fact}
    {t t' : Expr} (h : trueBody Fs t t' = true) :
    ∀ (fuel : Int) (env : Env) (r : Bool), (∀ f ∈ Fs, f.Holds O P fuel env) →
      ftruth noGraph O P fuel env t = .Ok r → ∃ m, ftruth noGraph O P m env t' = .Ok r := by
  intro fuel env r _ ht
  unfold trueBody at h
  split at h
  · next ps =>
    rw [← exprEq_eq _ _ _ h]
    rw [Inox.FMono.ftruth_forall] at ht
    obtain ⟨_, hcase⟩ := Inox.FMono.asmC_inv hO ht
    rcases hcase with ⟨rfl, vs, _, m, hm⟩ | ⟨rfl, _⟩
    · cases env with
      | Env tys vars =>
      cases hb : bind_all (param_ids ps) vs with
      | Ok bs =>
        simp only [ftinstanceA, hb] at hm
        have h1 : ftruth noGraph O P m (.Env tys (append_env bs vars)) (.BooleanLiteral true) =
            .Ok true := Inox.FMono.ftruth_of_bool (by simp [fevalA])
        rw [h1] at hm
        cases hm
      | Stuck => simp [ftinstanceA, hb] at hm
      | OutOfFuel => simp [ftinstanceA, hb] at hm
    · exact ⟨0, Inox.FMono.ftruth_of_bool (by simp [fevalA])⟩
  · cases h

end Inox.Steps.DropPart
