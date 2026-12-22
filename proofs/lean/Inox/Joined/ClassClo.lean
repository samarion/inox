/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ClassLower

/-!
# Closures of one lambda with captured values of one class

The closures of a lambda whose body type checks (`tcE`) are related at their type (`TR.clo`)
where their environments are related at the types of the variables (`TEnv`). Where the captured
values are only of one class (`CSame`) variable by variable, the closures are of one class at
their type: the environment of the first is changed into that of the second one variable at a
time, along the steps of the class of the value of that variable.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-- Each variable of `Γ` has values in both environments, related by `R` at its type without
refinements, or a value in neither, as the variables that a lambda doesn't read in the
environments that it captures. -/
def EnvRel (R : Ty → Value → Value → Prop) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  ∀ x T, ibVarTy Γ x = some T →
    (∃ a a', lookup_var vs1 x = .Ok a ∧ lookup_var vs2 x = .Ok a' ∧ R (erase T) a a') ∨
    lookup_var vs1 x = .Stuck ∧ lookup_var vs2 x = .Stuck

/-- Environments whose variables of `Γ` have values of one class at their types. -/
abbrev EnvSame (O : Oracle) (P : Program) (Γ : List (Id × Ty)) (vs1 vs2 : List Binding) : Prop :=
  EnvRel (CSame O P) Γ vs1 vs2

theorem EnvRel.mono {R S : Ty → Value → Value → Prop} (hRS : ∀ T a b, R T a b → S T a b)
    {Γ : List (Id × Ty)} {vs1 vs2 : List Binding} (h : EnvRel R Γ vs1 vs2) : EnvRel S Γ vs1 vs2 :=
  fun x T hx => (h x T hx).imp_left fun ⟨a, a', h1, h2, h3⟩ => ⟨a, a', h1, h2, hRS _ _ _ h3⟩

/-- The environments that a term captures keep `EnvRel`. -/
theorem EnvRel.trim {R : Ty → Value → Value → Prop} {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : EnvRel R Γ vs1 vs2) (e : Expr) :
    EnvRel R Γ (sort_bindings (trim_vars e [] vs1)) (sort_bindings (trim_vars e [] vs2)) := by
  intro x T hx
  by_cases hfr : occurs_free x e = true
  · rw [Inox.Canon.lookup_sort_trim hfr, Inox.Canon.lookup_sort_trim hfr]
    exact h x T hx
  · have hn : ∀ l, lookup_var (sort_bindings (trim_vars e [] l)) x = .Stuck := fun l =>
      Inox.Canon.lookup_not_mem fun v hm =>
        hfr ((Inox.Canon.mem_trim e [] l x v).1 (Inox.Canon.mem_sort.mp hm)).1
    exact .inr ⟨hn _, hn _⟩

/-- Environments whose variables of `Γ` have related values are of `TEnv`. -/
theorem tenv_of_vals {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : EnvRel (TR O P) Γ vs1 vs2) : TEnv O P Γ vs1 vs2 := by
  refine ⟨fun x T a hx ha => ?_, fun x T a a' hx ha ha' => ?_, fun x T hx hs => ?_⟩
  · rcases h x T hx with ⟨_, _, -, h2, -⟩ | ⟨h1, -⟩
    · rw [h2]; exact fun h => by cases h
    · rw [h1] at ha; cases ha
  · rcases h x T hx with ⟨b, b', h1, h2, h3⟩ | ⟨h1, -⟩
    · rw [h1] at ha; rw [h2] at ha'
      cases ha; cases ha'; exact h3
    · rw [h1] at ha; cases ha
  · rcases h x T hx with ⟨_, _, h1, -, -⟩ | ⟨-, h2⟩
    · rw [h1] at hs; cases hs
    · exact h2

/-- Closures of one lambda in environments that bind the types alike and whose values of its free
variables are equivalent, or both missing, are equivalent. -/
theorem clo_ev {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs1 vs2 : List Binding}
    (h : ∀ z, occurs_free z (.Lambda ps b) = true →
      Inox.Equivalent.RR Inox.Equivalent.EV (lookup_var vs1 z) (lookup_var vs2 z)) :
    Inox.Equivalent.EV (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  obtain ⟨xs, hx, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self tys)
    Inox.Equivalent.Diag.nil (Expr.Lambda ps b)
  refine Inox.Equivalent.ev_closure (pairs := xs) (by have h := hx; unfold pair_expr at h; exact h) ?_
  rw [Inox.Equivalent.captures_iff]
  intro x y hm
  obtain rfl := hd x y hm
  obtain ⟨h1, -⟩ := Inox.Equivalent.fr_expr hx hm
  rw [Inox.Equivalent.lookup_eq]
  have := h x h1
  cases h1 : lookup_var vs1 x <;> cases h2 : lookup_var vs2 x <;> rw [h1, h2] at this
  case Ok.Ok => simpa [Inox.Equivalent.lk, Inox.Equivalent.RR] using this
  case Stuck.Stuck => simp [Inox.Equivalent.lk]
  case OutOfFuel.OutOfFuel => exact absurd h1 (Inox.Equivalent.lookup_not_oof _ _)
  all_goals exact this.elim

section
variable (GT : List (Id × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
  (Γ : List (Id × Ty)) {U : Ty} {ps : List Param} {b : Expr} (tys : List TypeBinding)
  (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
    (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U) (htag : TyAgree σ tys)

include hGT hb htag

/-- Closures of environments whose variables of `Γ` have values related both ways, each related to
itself, are of one step of a class at their type. -/
theorem clo_cstep {vs1 vs2 : List Binding} (h : EnvRel (fun T a b => ∀ W, World O P W → TR W P T a b ∧
      TR W P T b a ∧ TR W P T a a ∧ TR W P T b b) Γ vs1 vs2) :
    CStep O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  have tr : ∀ {W : Oracle} {l1 l2 : List Binding}, TEnv W P Γ l1 l2 →
      TR W P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys l1)) (.ClosureV ps b (.Env tys l2)) :=
    fun h => TR.clo GT hGT σ Γ hb h.1 h.2.1 h.2.2 htag
  have sw : ∀ {S : Ty → Value → Value → Prop} {l1 l2 : List Binding},
      EnvRel (fun T a b => S T b a) Γ l1 l2 → EnvRel S Γ l2 l1 := fun h x T hx =>
    (h x T hx).imp (fun ⟨a, a', h1, h2, h3⟩ => ⟨a', a, h2, h1, h3⟩) And.symm
  have dl : ∀ {S : Ty → Value → Prop} {l1 l2 : List Binding}, EnvRel (fun T a _ => S T a) Γ l1 l2 →
      EnvRel (fun T a b => a = b ∧ S T a) Γ l1 l1 := fun h x T hx =>
    (h x T hx).imp (fun ⟨a, _, h1, _, h3⟩ => ⟨a, a, h1, h1, rfl, h3⟩) fun h => ⟨h.1, h.1⟩
  have self : ∀ {W : Oracle} {l1 l2 : List Binding}, EnvRel (fun T a _ => TR W P T a a) Γ l1 l2 →
      EnvRel (TR W P) Γ l1 l1 := fun h => (dl h).mono fun _ _ _ h => h.1 ▸ h.2
  exact ⟨fun W hW => tr (tenv_of_vals (self (h.mono fun _ _ _ h => (h W hW).2.2.1))),
    fun W hW => tr (tenv_of_vals (self (l2 := vs1) (sw (S := fun T a _ => TR W P T a a)
      (h.mono fun _ _ _ h => (h W hW).2.2.2)))),
    .inl fun W hW => ⟨tr (tenv_of_vals (h.mono fun _ _ _ h => (h W hW).1)),
      tr (tenv_of_vals (sw (h.mono fun _ _ _ h => (h W hW).2.1)))⟩⟩

/-- Closures of one lambda whose variables of `Γ` have values of one class in their
environments, variable by variable, are of one class at their type. -/
theorem clo_csame {vs1 vs2 : List Binding} (h : EnvSame O P Γ vs1 vs2) :
    CSame O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) := by
  -- an environment on either side is related to itself
  have self : ∀ {T a}, SelfT O P T a → ∀ W, World O P W →
      TR W P T a a ∧ TR W P T a a ∧ TR W P T a a ∧ TR W P T a a :=
    fun h W hW => ⟨h W hW, h W hW, h W hW, h W hW⟩
  -- the environment changed at the variables of `zs`
  suffices key : ∀ (zs : List Id) (l : List Binding), EnvSame O P Γ l vs2 →
      (∀ x T, ibVarTy Γ x = some T → x ∉ zs → lookup_var l x = lookup_var vs2 x) →
      CSame O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys l)) (.ClosureV ps b (.Env tys vs2)) from
    key (Γ.map Prod.fst) vs1 h fun x T hx hn => absurd (List.mem_map.mpr (ibVarTy_mem hx)) hn
  intro zs
  induction zs with
  | nil =>
    intro l hl hag
    refine .step (clo_cstep GT hGT σ Γ tys hb htag fun x T hx => ?_)
    rcases h x T hx with ⟨_, a', -, h2, h3⟩ | ⟨-, h2⟩
    · exact .inl ⟨a', a', (hag x T hx (by simp)).trans h2, h2, self (csame_self h3).2⟩
    · exact .inr ⟨(hag x T hx (by simp)).trans h2, h2⟩
  | cons z zs ih =>
    intro l hl hag
    -- a variable that `Γ` doesn't have, or without values, needs no step
    have skip : (∀ T, ibVarTy Γ z = some T → lookup_var l z = lookup_var vs2 z) →
        CSame O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
          (erase U)) (.ClosureV ps b (.Env tys l)) (.ClosureV ps b (.Env tys vs2)) := fun hz =>
      ih l hl fun x T hx hn => by
        by_cases hxz : x = z
        · subst hxz; exact hz T hx
        · exact hag x T hx (by simp [hxz, hn])
    cases hz : ibVarTy Γ z with
    | none => exact skip fun T h => by rw [hz] at h; cases h
    | some Tz =>
      rcases hl z Tz hz with ⟨a, a', ha, ha', haa⟩ | ⟨h1, h2⟩
      rotate_left
      · exact skip fun _ _ => h1.trans h2.symm
      -- `l` with a value of `z`, against `l` with another
      have bind : ∀ {c c' : Value} {l1 l2 : List Binding}, CStep O P (erase Tz) c c' →
          lookup_var l1 z = .Ok c → lookup_var l2 z = .Ok c' →
          (∀ x, x ≠ z → lookup_var l1 x = lookup_var l x) →
          (∀ x, x ≠ z → lookup_var l2 x = lookup_var l x) →
          CSame O P (.FunctionType (erase_all ((param_types ps).map
            (esubst fun x => σ.lookup x))) (erase U))
            (.ClosureV ps b (.Env tys l1)) (.ClosureV ps b (.Env tys l2)) := by
        intro c c' l1 l2 hc h1 h2 e1 e2
        have key : ∀ {c c' : Value} {l1 l2 : List Binding}, (∀ W, World O P W →
            TR W P (erase Tz) c c' ∧ TR W P (erase Tz) c' c ∧ TR W P (erase Tz) c c ∧
              TR W P (erase Tz) c' c') →
            lookup_var l1 z = .Ok c → lookup_var l2 z = .Ok c' →
            (∀ x, x ≠ z → lookup_var l1 x = lookup_var l x) →
            (∀ x, x ≠ z → lookup_var l2 x = lookup_var l x) →
            CStep O P (.FunctionType (erase_all ((param_types ps).map
              (esubst fun x => σ.lookup x))) (erase U))
              (.ClosureV ps b (.Env tys l1)) (.ClosureV ps b (.Env tys l2)) := by
          intro c c' l1 l2 hc h1 h2 e1 e2
          refine clo_cstep GT hGT σ Γ tys hb htag fun x T hx => ?_
          by_cases hxz : x = z
          · subst hxz
            rw [hz] at hx; cases hx
            exact .inl ⟨c, c', h1, h2, hc⟩
          · rw [e1 x hxz, e2 x hxz]
            exact (hl x T hx).imp (fun ⟨e, _, he, _, h3⟩ => ⟨e, e, he, he, self (csame_self h3).1⟩)
              fun h => ⟨h.1, h.1⟩
        obtain ⟨h11, h22, h12 | hev⟩ := hc
        · exact .step (key (fun W hW => ⟨(h12 W hW).1, (h12 W hW).2, h11 W hW, h22 W hW⟩) h1 h2 e1 e2)
        · refine .step ⟨(key (self h11) h1 h1 e1 e1).1, (key (self h22) h2 h2 e2 e2).1,
            .inr (clo_ev fun x _ => ?_)⟩
          by_cases hxz : x = z
          · subst hxz; rw [h1, h2]; exact hev
          · rw [e1 x hxz, e2 x hxz]; exact Inox.Equivalent.RR.refl_ev _
      have hb1 : ∀ c, lookup_var (.Binding z c :: l) z = .Ok c := fun c => by simp [lookup_var]
      have hb2 : ∀ c x, x ≠ z → lookup_var (.Binding z c :: l) x = lookup_var l x := fun c x hx => by
        simp [lookup_var, hx]
      -- `z` bound to the values of the class of its value, one step at a time
      have h1 : ∀ c c', CSame O P (erase Tz) c c' →
          CSame O P (.FunctionType (erase_all ((param_types ps).map
            (esubst fun x => σ.lookup x))) (erase U))
            (.ClosureV ps b (.Env tys (.Binding z c :: l)))
            (.ClosureV ps b (.Env tys (.Binding z c' :: l))) := by
        intro c c' hc
        induction hc with
        | step hs => exact bind hs (hb1 _) (hb1 _) (hb2 _) (hb2 _)
        | symm _ ih => exact .symm ih
        | trans _ _ ih1 ih2 => exact .trans ih1 ih2
      refine .trans (bind (cstep_self (csame_self haa).1) ha (hb1 a) (fun _ _ => rfl) (hb2 a))
        (.trans (h1 _ _ haa) (ih _ (fun x T hx => ?_) fun x T hx hn => ?_))
      · by_cases hxz : x = z
        · subst hxz
          rw [hz] at hx; cases hx
          exact .inl ⟨a', a', hb1 a', ha', .step (cstep_self (csame_self haa).2)⟩
        · rw [hb2 a' x hxz]; exact hl x T hx
      · by_cases hxz : x = z
        · subst hxz; rw [hb1, ha']
        · rw [hb2 a' x hxz]; exact hag x T hx (by simp [hxz, hn])

/-- `clo_csame`, of the codes of the closures (`chainCodeT`): a lambda has one code whatever the
values of one class that it captures. -/
theorem clo_code {vs1 vs2 : List Binding} (h : EnvSame O P Γ vs1 vs2) {T : Ty}
    (hT : T = .FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) :
    chainCodeT O P T (.ClosureV ps b (.Env tys vs1)) =
      chainCodeT O P T (.ClosureV ps b (.Env tys vs2)) :=
  hT ▸ chainCodeT_eq (clo_csame GT hGT σ Γ tys hb htag h)

end

/-- Values of type-checked closures are related to themselves with every oracle. -/
theorem selfT_of_tcv {O' : Oracle} {T : Ty} {v : Value} (h : TCV O' P T v) : SelfT O P T v :=
  fun _ _ => tcv_tr (tcv_oracle h)

/-- Values of one code at a type, the first related to itself there, are of one class. -/
theorem csame_of_code {T : Ty} {v w : Value} (hv : SelfT O P T v)
    (h : chainCodeT O P T v = chainCodeT O P T w) : CSame O P T v w := by
  rcases (chainCodeT_inv h).2 with rfl | h
  · exact .step (cstep_self hv)
  · exact h

section

/-! ## Captured values and their codes -/

/-- Values of the variables of `Γ` with the codes, at their types, of values of `TCV` there: the
environments give lambdas closures of one class. -/
theorem envSame_of_codes {Γ : List (Id × Ty)} {vs1 vs2 : List Binding}
    (h : EnvRel (fun T a b => TCV O P T a ∧ chainCodeT O P T a = chainCodeT O P T b) Γ vs1 vs2) :
    EnvSame O P Γ vs1 vs2 :=
  h.mono fun _ _ _ h => csame_of_code (selfT_of_tcv h.1) h.2

/-- The closures of a lambda whose body type checks, capturing values of `TCV` from one
environment and any values of the same codes from another, have one code: the query passes a
function that it lifts the lambda to the codes of the captured values only. -/
theorem capture_code {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {σ Γ : List (Id × Ty)} {U T : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (htag : TyAgree σ tys) {vs1 vs2 : List Binding}
    (h : EnvRel (fun T a b => TCV O P T a ∧ chainCodeT O P T a = chainCodeT O P T b) Γ vs1 vs2)
    (hT : T = .FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) :
    chainCodeT O P T (.ClosureV ps b (capture (.Env tys vs1) (.Lambda ps b))) =
      chainCodeT O P T (.ClosureV ps b (capture (.Env tys vs2) (.Lambda ps b))) :=
  clo_code GT hGT σ Γ tys hb htag ((envSame_of_codes h).trim _) hT

/-- The closure of a lambda in an environment that binds types, equivalent to that in the same
environment without types, has the code of the closure over any values of the codes of its captured
values: the lambda reads its types only through its instance (`EV`), whose body type checks. -/
theorem lam_code {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT)
    {Γ : List (Id × Ty)} {U T : Ty} {ps : List Param} {b : Expr}
    (hb : tcE (pCs P) (pSs P) GT [] ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => List.lookup x []))) ++ Γ) b = some U)
    {tys : List TypeBinding} {vs1 vs2 : List Binding}
    (h : EnvRel (fun T a b => TCV O P T a ∧ chainCodeT O P T a = chainCodeT O P T b) Γ vs1 vs2)
    (hT : T = .FunctionType (erase_all ((param_types ps).map (esubst fun x => List.lookup x [])))
      (erase U)) {ps0 : List Param} {b0 : Expr}
    (hs : SelfT O P T (.ClosureV ps0 b0 (.Env tys vs1)))
    (he : Inox.Equivalent.EV (.ClosureV ps0 b0 (.Env tys vs1)) (.ClosureV ps b (.Env [] vs1))) :
    chainCodeT O P T (.ClosureV ps0 b0 (.Env tys vs1)) =
      chainCodeT O P T (.ClosureV ps b (.Env [] vs2)) := by
  have h1 : SelfT O P T (.ClosureV ps b (.Env [] vs1)) := fun W _ => by
    subst hT
    have hE := tenv_of_tcv (O' := W) (P := P) (Γ := Γ) (vs := vs1) fun x T a hx ha => by
      rcases h x T hx with ⟨a', _, h1, _, h2, _⟩ | ⟨h1, _⟩
      · rw [h1] at ha; cases ha; exact h2
      · rw [h1] at ha; cases ha
    exact .clo GT hGT [] Γ hb hE.1 hE.2.1 hE.2.2 tyAgree_nil
  exact (chainCodeT_eq (.step ⟨hs, h1, .inr he⟩)).trans
    (clo_code GT hGT [] Γ [] hb tyAgree_nil (envSame_of_codes h) hT)

end
end Inox.Joined
