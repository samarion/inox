/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ContractCheck
import Inox.Joined.TypeWitness
import Inox.Lowered.GuardTotal

/-!
# The arguments where the typing of a function value doesn't hold

A typing may be undetermined, such as that of a function value that assumes a proposition that isn't
determined: the oracle answers it by `false`, and there may be no arguments where the function value
fails that are known to be of the types of the parameters. `openTy` accepts the types of which a
value is unless its typing is determined to fail (`typed_of_open`): first-order types, with
refinements whose predicates always have a value.

At a function type of such parameters, of any result, a function value of the erased type that isn't
of the type has arguments of the types of the parameters where it fails, whether its typing is
determined or not (`fn_witness`, `pi_witness`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Local

set_option linter.unusedSectionVars false

/-- The kind of the values of a type, if they are integers or Booleans. -/
def baseK : Ty → Option SK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RefinementType _ T _ => baseK T
  | _ => none

/-- The kinds of variables, and that of `x`, of the type `T`. -/
def bindK (Δ : List (Id × SK)) (x : Id) (T : Ty) : List (Id × SK) :=
  match baseK T with
  | some k => (x, k) :: Δ
  | none => Δ.filter fun p => !decide (p.1 = x)

/-- The kinds of variables, and those of the parameters `ps`. -/
def bindKs : List (Id × SK) → List Param → List (Id × SK)
  | Δ, [] => Δ
  | Δ, .Param x T :: ps => bindKs (bindK Δ x T) ps

mutual
/-- The values of the type are those whose typings aren't determined to fail: the type has
refinements at the top, in the components of tuples and in those of dependent tuples only, by
predicates that have a value (`tk`), of types whose values type-checked closures tell. -/
def openTy (cs : List Constructor) (ss : List ADTSort) (fk : GFK) (Δ : List (Id × SK)) : Ty → Bool
  | .RefinementType x B p => openTy cs ss fk Δ B &&
    match tk false fk (bindK Δ x B) p with | some (.bool, _) => true | _ => false
  | .TupleType Ts => openTys cs ss fk Δ Ts
  | .SigmaType ps U => openTyP cs ss fk Δ ps && openTy cs ss fk (bindKs Δ ps) U
  | T => isErased T && rawTy cs ss T && tcvTy ss (tcvSorts cs ss) T
/-- `openTy` of each type. -/
def openTys (cs : List Constructor) (ss : List ADTSort) (fk : GFK) (Δ : List (Id × SK)) :
    List Ty → Bool
  | [] => true
  | T :: Ts => openTy cs ss fk Δ T && openTys cs ss fk Δ Ts
/-- `openTy` of the types of parameters, each where those before it are bound. -/
def openTyP (cs : List Constructor) (ss : List ADTSort) (fk : GFK) (Δ : List (Id × SK)) :
    List Param → Bool
  | [] => true
  | .Param x T :: ps => openTy cs ss fk Δ T && openTyP cs ss fk (bindK Δ x T) ps
end

/-- The type is one of functions with parameters of types of `openTy`. -/
def openPs (cs : List Constructor) (ss : List ADTSort) (fk : GFK) : Ty → Bool
  | .FunctionType As _ => openTys cs ss fk [] As
  | .PiType ps _ => openTyP cs ss fk [] ps
  | _ => false

variable {O : Oracle} {P : Program} {fk : GFK}

/-- An expression of the fragment has one value, whatever the answers. -/
theorem tk_value (hO : O.Sound) (hP : fkOk false P fk = true) {Γ : List (Id × SK)} {env : Env}
    {e : Expr} {k : SK} {n : Nat} (hT : tk false fk Γ e = some (k, n)) (hE : EnvK Γ env) :
    ∃ v, k.has v ∧ ∀ qa, eval_with O qa P true n env e = .Ok v := by
  let A : Asm := ⟨fun _ _ _ => none, fun _ _ => none⟩
  rcases tk_done (A := A) (G := noGraph) hO (fun _ _ _ => rfl) hP n e Γ k n hT
      (Nat.le_refl _) env hE n (Int.le_refl _) with ⟨h, -⟩ | ⟨v, h, hv⟩
  · cases h
  · refine ⟨v, hv, fun qa => ?_⟩
    rw [Inox.FMono.feval_eq (fun _ _ => rfl)] at h
    refine eval_with_ok_mono (fun q hq => ?_) h
    cases q <;> simp [Inox.FMono.qaOf, A] at hq

theorem envK_filter {Δ : List (Id × SK)} {env : Env} (h : EnvK Δ env) {x : Id} {v : Value} :
    EnvK (Δ.filter fun p => !decide (p.1 = x)) (env_bind env x v) := by
  intro y k hy
  cases env with
  | Env tys vars =>
  have hyx : y ≠ x := by
    rintro rfl
    have := Inox.Lowered.mem_of_lookup hy
    simp at this
  have hy' : Δ.lookup y = some k := by
    rw [← hy]
    clear hy h
    induction Δ with
    | nil => rfl
    | cons p Δ ih =>
      obtain ⟨z, j⟩ := p
      by_cases hz : z = x
      · subst hz
        have : (y == z) = false := beq_false_of_ne hyx
        simp [List.lookup, this, ih]
      · simp only [List.filter_cons, hz, decide_false, Bool.not_false, ite_true, List.lookup_cons, ih]
  obtain ⟨w, hw, hk⟩ := h y k hy'
  exact ⟨w, by simpa [env_bind, env_vars, lookup_var, hyx, Ne.symm hyx] using hw, hk⟩

section Main
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hTW

theorem kind_of_open : ∀ {T : Ty} {k : SK}, baseK T = some k → ∀ {env : Env} {v : Value},
    openAns O (.has_type P env v T) = true → k.has v
  | .RefinementType x B p, k, hk, env, v, h => by
    have h := open_type hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact kind_of_open (T := B) (by simpa only [baseK] using hk) h.1
  | .IntegerType, k, hk, env, v, h => by
    have h := open_type hTW h
    simp only [baseK, Option.some.injEq] at hk
    subst hk
    cases v <;> simp [Oracle.rhsWith, prim_has_type] at h
    exact ⟨_, rfl⟩
  | .BooleanType, k, hk, env, v, h => by
    have h := open_type hTW h
    simp only [baseK, Option.some.injEq] at hk
    subst hk
    cases v <;> simp [Oracle.rhsWith, prim_has_type] at h
    exact ⟨_, rfl⟩

theorem envK_bindK {Δ : List (Id × SK)} {env env' : Env} (h : EnvK Δ env) {x : Id} {T : Ty}
    {v : Value} (hv : openAns O (.has_type P env' v T) = true) :
    EnvK (bindK Δ x T) (env_bind env x v) := by
  unfold bindK
  split
  · next k hk => exact envK_bind h (kind_of_open hTW hk hv)
  · exact envK_filter h

include hO

/-- A predicate that has a value holds unless that is determined to fail. -/
theorem holds_of_open (hP : fkOk false P fk = true) {Δ : List (Id × SK)} {env : Env} {p : Expr}
    {n : Nat} (hp : tk false fk Δ p = some (.bool, n)) (hE : EnvK Δ env)
    (h : openAns O (.holds P env p) = true) : O.holds P env p = true := by
  have h := open_holds hTW h
  simp only [Oracle.rhsWith, decide_eq_true_eq, Bool.and_eq_true] at h
  obtain ⟨m, v, hv, hh⟩ := h
  obtain ⟨w, ⟨b, rfl⟩, hw⟩ := tk_value hO hP hp hE
  have he := Inox.BridgeWith.eval_det hO (h := by rw [hv]; simp) (h' := by rw [hw]; simp)
  rw [hv, hw] at he
  cases he
  simp only [value_holds_with] at hh
  subst hh
  exact hTW.holds_of_eval_true hO (by rw [← eval_with_answer]; exact hw _)

variable (hP : fkOk false P fk = true)
include hP

mutual
/-- **A value is of a type of `openTy`** unless its typing is determined to fail. -/
theorem typed_of_open : ∀ (T : Ty) {Δ : List (Id × SK)}, openTy (pCs P) (pSs P) fk Δ T = true →
    ∀ {E : List Binding} {v : Value}, EnvK Δ (.Env [] E) →
      openAns O (.has_type P (.Env [] E) v T) = true → O.has_type P (.Env [] E) v T = true
  | .RefinementType x B p, Δ, hT, E, v, hE, h => by
    simp only [openTy, Bool.and_eq_true] at hT
    have h := open_type hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    refine (has_type_ref hO hTW).mpr ⟨typed_of_open B hT.1 hE h.1, ?_⟩
    have hp := hT.2
    split at hp
    · next hp' => exact holds_of_open hO hTW hP hp' (envK_bindK hTW hE h.1) h.2
    · cases hp
  | .TupleType Ts, Δ, hT, E, v, hE, h => by
    simp only [openTy] at hT
    have h := open_type hTW h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    exact (has_type_tuple hO hTW).mpr ⟨_, rfl, types_of_open Ts hT hE h⟩
  | .SigmaType ps U, Δ, hT, E, v, hE, h => by
    simp only [openTy] at hT
    have h := open_type hTW h
    cases v <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [Bool.and_eq_true] at hT
    exact (has_type_sigma hO hTW).mpr ⟨_, rfl, sigma_of_open ps U hT.1
      (fun hE h => typed_of_open U hT.2 hE h) hE h⟩
  | .IntegerType, _, hT, E, v, _, h | .BooleanType, _, hT, E, v, _, h
  | .UnitType, _, hT, E, v, _, h | .CharType, _, hT, E, v, _, h
  | .RealType, _, hT, E, v, _, h | .StringType, _, hT, E, v, _, h
  | .BVType _ _, _, hT, E, v, _, h | .FPType _ _, _, hT, E, v, _, h
  | .RoundingModeType, _, hT, E, v, _, h | .TypeParameter _, _, hT, E, v, _, h
  | .SetType _, _, hT, E, v, _, h | .BagType _, _, hT, E, v, _, h
  | .MapType _ _, _, hT, E, v, _, h | .ADTType _ _, _, hT, E, v, _, h
  | .FunctionType _ _, _, hT, E, v, _, h | .PiType _ _, _, hT, E, v, _, h
  | .PropType, _, hT, E, v, _, h => by
    simp only [openTy, Bool.and_eq_true] at hT
    have he := isErased_eq hT.1.1
    have := tcv_of_open hO hTW (by rw [he]; exact hT.2) h
    rw [he] at this
    exact typed_of_raw hO hTW _ hT.1.2 he E this
/-- `typed_of_open` position by position. -/
theorem types_of_open : ∀ (Ts : List Ty) {Δ : List (Id × SK)},
    openTys (pCs P) (pSs P) fk Δ Ts = true → ∀ {E : List Binding} {vs : List Value},
      EnvK Δ (.Env [] E) → openAns O (.have_types P (.Env [] E) vs Ts) = true →
        List.Forall₂ (fun v T => O.has_type P (.Env [] E) v T = true) vs Ts
  | [], _, _, _, vs, _, h => by
    have h := open_types hTW h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    exact .nil
  | T :: Ts, Δ, hT, E, vs, hE, h => by
    simp only [openTys, Bool.and_eq_true] at hT
    have h := open_types hTW h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true, Bool.and_eq_true] at h
    exact .cons (typed_of_open T hT.1 hE h.1) (types_of_open Ts hT.2 hE h.2)
/-- `typed_of_open` of the components of a dependent tuple. -/
theorem sigma_of_open : ∀ (ps : List Param) (U : Ty) {Δ : List (Id × SK)},
    openTyP (pCs P) (pSs P) fk Δ ps = true →
    (∀ {E : List Binding} {v : Value}, EnvK (bindKs Δ ps) (.Env [] E) →
      openAns O (.has_type P (.Env [] E) v U) = true → O.has_type P (.Env [] E) v U = true) →
    ∀ {E : List Binding} {vs : List Value},
      EnvK Δ (.Env [] E) → openAns O (.sigma_has_type P (.Env [] E) vs ps U) = true →
        SigmaTyped O P (.Env [] E) vs ps U
  | [], U, Δ, _, hU, E, vs, hE, h => by
    have h := open_sigma hTW h
    rcases vs with _ | ⟨v, _ | ⟨w, vs⟩⟩ <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    simp only [SigmaTyped]
    exact hU hE h
  | .Param x T :: ps, U, Δ, hT, hU, E, vs, hE, h => by
    simp only [openTyP, Bool.and_eq_true] at hT
    have h := open_sigma hTW h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true, Bool.and_eq_true] at h
    simp only [SigmaTyped, env_bind]
    exact ⟨typed_of_open T hT.1 hE h.1, sigma_of_open ps U hT.2 hU (envK_bindK hTW hE h.1) h.2⟩
end

/-- `typed_of_open` of arguments of dependent functions. -/
theorem params_of_open : ∀ (ps : List Param) {Δ : List (Id × SK)},
    openTyP (pCs P) (pSs P) fk Δ ps = true → ∀ {E : List Binding} {vs : List Value},
      EnvK Δ (.Env [] E) → openAns O (.params_have_types P (.Env [] E) vs ps) = true →
        ParamsTyped O P (.Env [] E) vs ps
  | [], _, _, _, vs, _, h => by
    have h := open_params hTW h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true] at h
    trivial
  | .Param x T :: ps, Δ, hT, E, vs, hE, h => by
    simp only [openTyP, Bool.and_eq_true] at hT
    have h := open_params hTW h
    cases vs <;> simp only [Oracle.rhsWith, Bool.false_eq_true, Bool.and_eq_true] at h
    exact ⟨typed_of_open hO hTW hP T hT.1 hE h.1,
      params_of_open ps hT.2 (envK_bindK hTW hE h.1) h.2⟩

end Main

section Witness
variable (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

omit hO in
/-- The arguments where a function value fails with answers that agree with determination are such
with the oracle's. -/
theorem failsAt_of_answers {qa : Question → Bool} (hqa : O.ConsistentC qa) {f : Value}
    {vs : List Value} {Q : Value → Prop}
    (h : ∀ n r, apply_with O qa P true n f vs = .Ok r → ¬ Q r) : FailsAt O P f vs Q :=
  fun n r ha => h n r (apply_answers hTW hqa (by rw [apply_with_answer']; exact ha))

/-- A function value of the erased type that isn't of `As → B`, whether that is determined or not,
fails at arguments that aren't determined not to be of the types `As`. -/
theorem fn_witness_open {E : List Binding} {f : Value} {As : List Ty} {B : Ty}
    (he : O.has_type P (.Env [] E) f (erase (.FunctionType As B)) = true)
    (hn : ¬ O.has_type P (.Env [] E) f (.FunctionType As B) = true) :
    ∃ vs, openAns O (.have_types P (.Env [] E) vs As) = true ∧
      FailsAt O P f vs fun r => O.has_type P (.Env [] E) r B = true := by
  simp only [erase] at he
  obtain ⟨_, _, _, _, -, hf, -, -⟩ := (has_type_fn hO hTW).mp he
  refine Classical.byContradiction fun hc => hn ?_
  simp only [not_exists, not_and] at hc
  refine fn_intro hO hTW (admittedFn_of_typed hO hTW he)
    (fun qa hqa vs n r ho ha => fn_result hTW hqa hf ha ho)
    (fun qa hqa vs n r ho ha => Classical.byContradiction fun hr => hc vs ho ?_)
    (fun hP qa hqa vs ho => Classical.byContradiction fun hr => hc vs ho ?_)
  · refine failsAt_of_answers hTW hqa fun m r' ha' => ?_
    rw [Inox.BridgeWith.apply_ok_unique hO ha' ha]; exact hr
  · exact failsAt_of_answers hTW hqa fun m r' ha' => absurd ⟨m, r', ha'⟩ hr

/-- `fn_witness_open` for a dependent function type. -/
theorem pi_witness_open {E : List Binding} {f : Value} {ps : List Param} {B : Ty}
    (he : O.has_type P (.Env [] E) f (erase (.PiType ps B)) = true)
    (hn : ¬ O.has_type P (.Env [] E) f (.PiType ps B) = true) :
    ∃ vs, openAns O (.params_have_types P (.Env [] E) vs ps) = true ∧
      ∀ bs, bind_all (param_ids ps) vs = .Ok bs →
        FailsAt O P f vs fun r => O.has_type P (.Env [] (append_env bs E)) r B = true := by
  simp only [erase] at he
  obtain ⟨_, _, _, _, -, hf, -, -⟩ := (has_type_fn hO hTW).mp he
  have hs := admittedFn_of_typed hO hTW (As := erase_params ps) (U := B)
    (by rw [erase_all_erase_params]; exact he)
  rw [erase_all_erase_params] at hs
  refine Classical.byContradiction fun hc => hn ?_
  simp only [not_exists, not_and] at hc
  refine pi_intro hO hTW hs
    (fun qa hqa vs n r bs _ ho ha => fn_result hTW hqa hf ha ho)
    (fun qa hqa vs n r bs hbs ho ha => Classical.byContradiction fun hr => hc vs ho ?_)
    (fun hP qa hqa vs ho => Classical.byContradiction fun hr => hc vs ho ?_)
  · intro bs' hbs'
    rw [hbs] at hbs'; cases hbs'
    refine failsAt_of_answers hTW hqa fun m r' ha' => ?_
    rw [Inox.BridgeWith.apply_ok_unique hO ha' ha]; exact hr
  · exact fun _ _ => failsAt_of_answers hTW hqa fun m r' ha' => absurd ⟨m, r', ha'⟩ hr

variable (hP : fkOk false P fk = true)
include hP

/-- **A function value that isn't of a type of parameters of `openTy` has arguments of their types
where it fails**, whether its typing is determined or not. -/
theorem fn_witness {E : List Binding} {f : Value} {As : List Ty} {B : Ty}
    (hAs : openTys (pCs P) (pSs P) fk [] As = true)
    (he : O.has_type P (.Env [] E) f (erase (.FunctionType As B)) = true)
    (hn : ¬ O.has_type P (.Env [] E) f (.FunctionType As B) = true) :
    ∃ vs, List.Forall₂ (fun v t => O.has_type P (.Env [] E) v t = true) vs As ∧
      FailsAt O P f vs fun r => O.has_type P (.Env [] E) r B = true := by
  obtain ⟨vs, ho, hf⟩ := fn_witness_open hO hTW he hn
  exact ⟨vs, types_of_open hO hTW hP As hAs (fun _ _ h => by simp at h) ho, hf⟩

/-- `fn_witness` for a dependent function type. -/
theorem pi_witness {E : List Binding} {f : Value} {ps : List Param} {B : Ty}
    (hps : openTyP (pCs P) (pSs P) fk [] ps = true)
    (he : O.has_type P (.Env [] E) f (erase (.PiType ps B)) = true)
    (hn : ¬ O.has_type P (.Env [] E) f (.PiType ps B) = true) :
    ∃ vs bs, ParamsTyped O P (.Env [] E) vs ps ∧ bind_all (param_ids ps) vs = .Ok bs ∧
      FailsAt O P f vs fun r => O.has_type P (.Env [] (append_env bs E)) r B = true := by
  obtain ⟨vs, ho, hf⟩ := pi_witness_open hO hTW he hn
  have hvs := params_of_open hO hTW hP ps hps (fun _ _ h => by simp at h) ho
  obtain ⟨bs, hbs⟩ := bind_all_of_paramsTyped hvs
  exact ⟨vs, bs, hvs, hbs, hf bs hbs⟩

end Witness

end Inox.Joined
