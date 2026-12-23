/- Copyright 2009-2026 EPFL, Lausanne -/
-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.VarFns
import Inox.BagInput.Unints
import Inox.BagInput.ClosedChecks
import Inox.BagInput.ContractsCheck

/-!
# The contracts of the encoded functions

The encoded input assumes the contracts of its functions (`InputRead.ContractsHold`) that `keepContract`
keeps, where those of the input hold (`contractsHold_of_keep`). The body of such a function is, at no
type arguments, the encoding of that of the function of the input (`Funs`), and so are the checks of
the refinements of its result (`postBody_enc`); so the closures of the two bodies relate
(`Rel.closure`). The parameters and the result are of pure types with refinements that encode to
themselves (`RefsOver`, `ParamsOver`): their values are of these types in the input exactly where they
are in the encoded program, and relate to themselves only (`refsOver_iff`, `paramsOver_iff`). Then the
contract of the input gives that of the encoded input (`contract_of_rel`, `contract_enc`). The
contracts of the input hold under any oracle that answers the questions about it alike
(`contractsHold_congr`), such as that of the encoded input.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.AsmConverse

section
variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop}

/-- The refinements of the type `U` of a result, each of which encodes to itself where the variable of
the result is of the kind `k`. -/
def PostEnc (N : Names) (S : Sig) (Te : Nat → Ty → Prop) (cl : Bool) (Γ : Id → Option Kind) (k : Kind)
    (u : Bool) : Ty → Prop
  | .RefinementType y T q => PostEnc N S Te cl Γ k u T ∧
      (Inox.Input.isProp q = false → Encodes N S Te cl (fun z => if z = y then some k else Γ z) q q .bool u)
  | _ => True

/-- The encoding of a body with the checks of the refinements of its result is that of the body, with
refinements that encode to themselves where they aren't propositions. -/
theorem postBody_enc {cl : Bool} {Γ : Id → Option Kind} {b b' : Expr} {k : Kind} {u : Bool} :
    ∀ U, Encodes N S Te cl Γ (postBody U b) (postBody U b') k u →
      Encodes N S Te cl Γ b b' k u ∧ PostEnc N S Te cl Γ k u U
  | .RefinementType y T q, h => by
    simp only [postBody] at h
    cases h with
    | let_ _ ha hb =>
      split at hb
      · next hq =>
        cases hb with
        | propAssume _ _ _ hv =>
          cases hv with
          | var _ _ hx =>
            simp only [ite_true, Option.some.injEq] at hx
            subst hx
            have ih := postBody_enc T ha
            exact ⟨ih.1, ih.2, fun h => by simp [hq] at h⟩
          | primOp hp _ _ => cases hp
        | primOp hp _ _ => cases hp
      · cases hb with
        | assume hp hv =>
          cases hv with
          | var _ _ hx =>
            simp only [ite_true, Option.some.injEq] at hx
            subst hx
            have ih := postBody_enc T ha
            exact ⟨ih.1, ih.2, fun _ => hp⟩
          | primOp hp _ _ => cases hp
        | primOp hp _ _ => cases hp
    | primOp hp _ _ => cases hp
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by
    simp only [postBody] at h
    exact ⟨h, trivial⟩

end

/-! ## The contract of a function that relates to one of the input -/

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- A function `f'` that relates to a function `f` of the input whose results at the arguments `PT` are
of `T`, and that has some where the input's functions are total, has results of `T'` at the arguments
`PT'`, where these are arguments of `PT` that relate to themselves, and `T` gives `T'` of the results
that relate. -/
theorem contract_of_rel (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) {ks : List Kind} {k : Kind}
    {f f' : Value} (hf : Rel O P N R E T0 S (.fn ks k) f f') {tot : Prop}
    {PT PT' : List Value → Prop} {T T' : List Value → Value → Prop}
    (hargs : ∀ vs, PT' vs → PT vs ∧ Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs))
    (hC : ∀ vs, PT vs → (∀ n r, apply O Ps true n f vs = .Ok r → T vs r) ∧
      (tot → ∃ n r, apply O Ps true n f vs = .Ok r))
    (hres : ∀ vs r r', PT' vs → Rel O P N R E T0 S k r r' → T vs r → T' vs r') :
    ∀ vs, PT' vs → (∀ n r', apply O P true n f' vs = .Ok r' → T' vs r') ∧
      (tot → ∃ n r', apply O P true n f' vs = .Ok r') := by
  intro vs hp'
  obtain ⟨hp, hR⟩ := hargs vs hp'
  have fwd : ∀ n r, apply O Ps true n f vs = .Ok r → ∃ r' m, Rel O P N R E T0 S k r r' ∧
      ∀ l, m ≤ l → apply O P true l f' vs = .Ok r' := fun n r h => by
    have := apply_fwd hB hSo hF ht hf hR O.answer O.answer (n := n) (v := r) (by simpa using h)
    simpa using this
  refine ⟨fun n r' h' => ?_, fun htot => ?_⟩
  · obtain ⟨r, hr⟩ := apply_back hB hSo hF ht hf hR O.answer O.answer (n := n) (v' := r')
      (by simpa using h')
    simp only [apply_with_answer'] at hr
    obtain ⟨r'', m, hRr, e⟩ := fwd n r hr
    have e1 := e (max n m) (Int.le_max_right n m)
    have e2 := (Inox.Bridge.apply_mono_all hB.sound (Int.le_max_left n m) f' vs).ok h'
    rw [e1] at e2
    cases e2
    exact hres vs r r' hp' hRr ((hC vs hp).1 n r hr)
  · obtain ⟨n, r, hr⟩ := (hC vs hp).2 htot
    obtain ⟨r', m, -, e⟩ := fwd n r hr
    exact ⟨m, r', e m (Int.le_refl m)⟩

end

/-! ## Expressions and their encodings, both ways -/

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

theorem eval_asmW (Q : Program) (n : Int) (env : Env) (e : Expr) :
    fevalA (Inox.FMono.asmW O.answer Q) noGraph O Q n env e = eval O Q true n env e := by
  rw [Inox.FMono.feval_with, eval_with_answer]

/-- Where an expression of the input has a value, its encoding has one that relates to it, from some
fuel on. -/
theorem expr_fwd (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) {Te : Nat → Ty → Prop}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te true Γ e e' k u)
    {env env' : Env} (hT : TysAt O N Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    {n : Int} {v : Value} (hv : eval O Ps true n env e = .Ok v) :
    ∃ v' m, Rel O P N R E T0 S k v v' ∧ ∀ l, m ≤ l → eval O P true l env' e' = .Ok v' := by
  have hA : AsmFwd true (Inox.FMono.asmW O.answer Ps) (Inox.FMono.asmW O.answer P) O Ps P N R E T0 S :=
    ⟨fun _ _ _ _ _ _ _ h => (by cases h), by simp [ht.2], nofun, nofun⟩
  rw [← eval_asmW] at hv
  obtain ⟨v', m, -, hRv, e⟩ := (encodes_both hB hSo hF hA.1 hA.2.2.2 hA.2.2.1 hA.2.1 n.toNat h
    fun _ => rfl).1 env env' hT hΓ n (Int.self_le_toNat _) v hv
  exact ⟨v', m, hRv, fun l hl => by rw [← eval_asmW]; exact e l hl⟩

/-- Where the encoding of an expression has a value, the expression has one that relates to it, at
the same fuel. -/
theorem expr_back (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) {Te : Nat → Ty → Prop}
    {Γ : Id → Option Kind} {e e' : Expr} {k : Kind} {u : Bool} (h : Encodes N S Te true Γ e e' k u)
    {env env' : Env} (hT : TysAt O N Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v')
    {n : Int} {v' : Value} (hv' : eval O P true n env' e' = .Ok v') :
    ∃ v, eval O Ps true n env e = .Ok v ∧ Rel O P N R E T0 S k v v' := by
  have hA : AsmFwd true (Inox.FMono.asmW O.answer Ps) (Inox.FMono.asmW O.answer P) O Ps P N R E T0 S :=
    ⟨fun _ _ _ _ _ _ _ h => (by cases h), by simp [ht.2], nofun, nofun⟩
  have hA' : AsmBack true (Inox.FMono.asmW O.answer Ps) (Inox.FMono.asmW O.answer P) O P N R E T0 S :=
    ⟨fun _ _ _ _ _ _ _ h => (by cases h), by simp [ht.2]⟩
  have hv0 := hv'
  rw [← eval_asmW] at hv'
  obtain ⟨v, ev⟩ := (encodes_back hB hSo hF hA (.refl _) hA' n.toNat h ⟨.inr rfl, fun _ => rfl⟩).1
    env env' hT hΓ n (Int.self_le_toNat _) v' hv'
  rw [eval_asmW] at ev
  obtain ⟨v2, m, hRv, e2⟩ := expr_fwd hB hSo hF ht h hT hΓ ev
  have h1 := e2 (max m n) (by omega)
  have h2 := (Inox.Bridge.eval_mono_all hB.sound (show n ≤ max m n by omega) e' env').ok hv0
  rw [h1] at h2
  cases h2
  exact ⟨v, ev, hRv⟩


/-- A Boolean that relates to a value of the encoded program is that value. -/
theorem rel_bool_eq {v v' : Value} (h : Rel O P N R E T0 S .bool v v') : ∃ b, v = .BoolV b ∧ v' = .BoolV b := by
  cases h; exact ⟨_, rfl, rfl⟩

/-- A Boolean expression of the input holds exactly where its encoding does. -/
theorem holds_enc_iff (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hTW : O.Answered)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {p p' : Expr} {u : Bool}
    (h : Encodes N S Te true Γ p p' .bool u)
    {env env' : Env} (hT : TysAt O N Te T0 (env_types env) (env_types env'))
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var (env_vars env) x = .Ok v ∧
      lookup_var (env_vars env') x = .Ok v' ∧ Rel O P N R E T0 S k v v') :
    O.holds Ps env p = true ↔ O.holds P env' p' = true := by
  have hO := hB.sound
  constructor
  · intro hp
    rw [(hTW.so hO).holds _ _ _ (hTW.wf hp)] at hp
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hp
    obtain ⟨n, v, hv, hh⟩ := hp
    obtain ⟨v', m, hr, e⟩ := expr_fwd hB hSo hF ht h hT hΓ hv
    obtain ⟨b, rfl, rfl⟩ := rel_bool_eq hr
    simp only [value_holds] at hh
    subst hh
    exact hTW.holds_of_eval_true hO (e m (Int.le_refl m))
  · intro hp
    rw [(hTW.so hO).holds _ _ _ (hTW.wf hp)] at hp
    simp only [decide_eq_true_eq, Bool.and_eq_true] at hp
    obtain ⟨n, v', hv, hh⟩ := hp
    obtain ⟨v, e, hr⟩ := expr_back hB hSo hF ht h hT hΓ hv
    obtain ⟨b, rfl, rfl⟩ := rel_bool_eq hr
    simp only [value_holds] at hh
    subst hh
    exact hTW.holds_of_eval_true hO e

end


/-- A value is of a refinement where it is of its base and the predicate holds of it. -/
theorem has_type_ref_iff {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {Q : Program} {env : Env}
    {v : Value} {y : Id} {T : Ty} {q : Expr} :
    O.has_type Q env v (.RefinementType y T q) = true ↔
      O.has_type Q env v T = true ∧ O.holds Q (env_bind env y v) q = true := by
  constructor
  · intro h
    rw [(hTW.so hO).has_type _ _ _ _ (hTW.wf h)] at h
    simpa only [Bool.and_eq_true] using h
  · rintro ⟨h1, h2⟩
    exact hTW.up_has_type hO fun qa hqa => by
      simp only [Oracle.rhsWith, Bool.and_eq_true]
      exact ⟨hqa _ h1, hqa _ h2⟩

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- A type of refinements of a pure type, whose predicates encode to themselves, at the kind `k` of the
values of the pure type, in the context `Γ`. -/
def RefsOver (N : Names) (S : Sig) (Te : Nat → Ty → Prop) (Γ : Id → Option Kind) (k : Kind) (u : Bool) :
    Ty → Prop
  | .RefinementType y T q => RefsOver N S Te Γ k u T ∧
      Encodes N S Te true (fun z => if z = y then some k else Γ z) q q .bool u
  | T => PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] T ∧ k = pureKind S.paramKind T

/-- The values of a type of `RefsOver` are the same in the input and in the encoded program, in
environments that relate. -/
theorem refsOver_iff (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hTW : O.Answered)
    {Te : Nat → Ty → Prop} {Γ : Id → Option Kind} {k : Kind} {u : Bool} {tys tys' : List TypeBinding}
    {vars vars' : List Binding} (hT : TysAt O N Te T0 tys tys')
    (hΓ : ∀ x k, Γ x = some k → ∃ v v', lookup_var vars x = .Ok v ∧
      lookup_var vars' x = .Ok v' ∧ Rel O P N R E T0 S k v v') (v : Value) :
    ∀ U, RefsOver N S Te Γ k u U →
      (O.has_type Ps (.Env tys vars) v U = true ↔ O.has_type P (.Env tys' vars') v U = true) ∧
      (O.has_type Ps (.Env tys vars) v U = true → Rel O P N R E T0 S k v v) ∧
      (O.has_type Ps (.Env tys vars) v U = true → ∀ v', Rel O P N R E T0 S k v v' → v' = v)
  | .RefinementType y T q, ⟨hU, hq⟩ => by
    have hO := hB.sound
    have ih := refsOver_iff hB hSo hF ht hTW hT hΓ v T hU
    have hq' : ∀ hr : Rel O P N R E T0 S k v v,
        O.holds Ps (env_bind (.Env tys vars) y v) q = true ↔
          O.holds P (env_bind (.Env tys' vars') y v) q = true := fun hr =>
      holds_enc_iff hB hSo hF ht hTW hq (env := env_bind (.Env tys vars) y v)
        (env' := env_bind (.Env tys' vars') y v) (by simpa [env_bind, env_types] using hT)
        fun z kz hz => by
          simp only [env_bind, env_vars, lookup_var] at hz ⊢
          by_cases e : z = y
          · subst e
            simp only [ite_true, Option.some.injEq] at hz
            subst hz
            exact ⟨v, v, by simp, by simp, hr⟩
          · simp only [e, ite_false] at hz
            simp only [e]
            exact hΓ z kz hz
    rw [has_type_ref_iff hO hTW, has_type_ref_iff hO hTW]
    refine ⟨⟨fun ⟨h1, h2⟩ => ⟨ih.1.1 h1, (hq' (ih.2.1 h1)).1 h2⟩, fun ⟨h1, h2⟩ => ?_⟩,
      fun ⟨h1, _⟩ => ih.2.1 h1, fun ⟨h1, _⟩ => ih.2.2 h1⟩
    have h1' := ih.1.2 h1
    exact ⟨h1', (hq' (ih.2.1 h1')).2 h2⟩
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by
    obtain ⟨hp, rfl⟩ := h
    have hO := hB.sound
    have hC := hF.2.2.2
    have pS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
    have pP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
    have e := has_type_same hO hB.sortsS hB.sortsP hSo.1 pS pP
      (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS)) (sizeOf v) v
      (Nat.le_refl _) 0 (tenv := tys) (tenv' := tys') vars vars' hp (by simp [Cond])
    refine ⟨by rw [e], fun hv => ?_, fun hv v' hr => ?_⟩
    · exact rel_pure hO hSo hB.sortsS pS (sizeOf v) v (Nat.le_refl _) 0 vars hp (by simp [Cond]) hv
    · exact rel_pure_eq hO hSo hB.sortsS pS (sizeOf v) v (Nat.le_refl _) 0 vars hp (by simp [Cond]) hv v' hr


/-- Parameters of types of `RefsOver` at the kinds `ks`, each in the context of the ones before it. -/
def ParamsOver (N : Names) (S : Sig) (Te : Nat → Ty → Prop) (u : Bool) :
    (Id → Option Kind) → List Param → List Kind → Prop
  | _, [], [] => True
  | Γ, .Param x t :: ps, k :: ks => RefsOver N S Te Γ k u t ∧
      ParamsOver N S Te u (fun z => if z = x then some k else Γ z) ps ks
  | _, _, _ => False

/-- Arguments of parameters of `ParamsOver` are of their types in the input exactly where they are in
the encoded program, and then relate to themselves. -/
theorem paramsOver_iff (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hTW : O.Answered)
    {Te : Nat → Ty → Prop} {u : Bool} {tys tys' : List TypeBinding} (hT : TysAt O N Te T0 tys tys') :
    ∀ (ps : List Param) (ks : List Kind) (Γ : Id → Option Kind) (vars vars' : List Binding),
      ParamsOver N S Te u Γ ps ks →
      (∀ x k, Γ x = some k → ∃ v v', lookup_var vars x = .Ok v ∧
        lookup_var vars' x = .Ok v' ∧ Rel O P N R E T0 S k v v') → ∀ vs,
      (Inox.Lowered.ParamsTyped O Ps (.Env tys vars) vs ps ↔ Inox.Lowered.ParamsTyped O P (.Env tys' vars') vs ps) ∧
      (Inox.Lowered.ParamsTyped O Ps (.Env tys vars) vs ps →
        Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs))
  | [], [], _, _, _, _, _, [] => ⟨Iff.rfl, fun _ => .tupleNil⟩
  | [], [], _, _, _, _, _, _ :: _ => ⟨Iff.rfl, fun h => by simp [Inox.Lowered.ParamsTyped] at h⟩
  | .Param x t :: ps, k :: ks, Γ, vars, vars', ⟨hU, hps⟩, hΓ, [] =>
    ⟨Iff.rfl, fun h => by simp [Inox.Lowered.ParamsTyped] at h⟩
  | .Param x t :: ps, k :: ks, Γ, vars, vars', ⟨hU, hps⟩, hΓ, v :: vs => by
    have h1 := refsOver_iff hB hSo hF ht hTW hT hΓ v t hU
    replace h1 := And.intro h1.1 h1.2.1
    have hΓ' : ∀ hr : Rel O P N R E T0 S k v v, ∀ z kz,
        (fun z => if z = x then some k else Γ z) z = some kz → ∃ w w',
          lookup_var (.Binding x v :: vars) z = .Ok w ∧ lookup_var (.Binding x v :: vars') z = .Ok w' ∧
            Rel O P N R E T0 S kz w w' := fun hr z kz hz => by
      by_cases e : z = x
      · subst e
        simp only [ite_true, Option.some.injEq] at hz
        subst hz
        exact ⟨v, v, by simp [lookup_var], by simp [lookup_var], hr⟩
      · simp only [e, ite_false] at hz
        obtain ⟨w, w', h1, h2, h3⟩ := hΓ z kz hz
        exact ⟨w, w', by simp [lookup_var, e, h1], by simp [lookup_var, e, h2], h3⟩
    simp only [Inox.Lowered.ParamsTyped, env_bind]
    constructor
    · constructor
      · rintro ⟨hv, hr⟩
        exact ⟨h1.1.1 hv, ((paramsOver_iff hB hSo hF ht hTW hT ps ks _ _ _ hps (hΓ' (h1.2 hv)) vs).1).1 hr⟩
      · rintro ⟨hv, hr⟩
        have hv0 := h1.1.2 hv
        exact ⟨hv0, ((paramsOver_iff hB hSo hF ht hTW hT ps ks _ _ _ hps (hΓ' (h1.2 hv0)) vs).1).2 hr⟩
    · rintro ⟨hv, hr⟩
      exact .tupleCons (h1.2 hv) ((paramsOver_iff hB hSo hF ht hTW hT ps ks _ _ _ hps (hΓ' (h1.2 hv)) vs).2 hr)
  | [], _ :: _, _, _, _, h, _, _ => by simp [ParamsOver] at h
  | _ :: _, [], _, _, _, h, _, _ => by simp [ParamsOver] at h


/-! ## The contract of a function of the encoded program -/

/-- The contract of the function `c` at the type arguments `θ` in the program `Q`, as
`InputRead.ContractsHold` says, where `tot` says whether functions are total. -/
def ContractAt (O : Oracle) (Q : Program) (tot : Bool) (c : Contract) (θ : List Ty) : Prop :=
  ∀ vs bs, Inox.Lowered.ParamsTyped O Q (.Env (bind_types c.tparams θ []) []) vs c.ps →
    bind_all (param_ids c.ps) vs = .Ok bs →
    (∀ n r, eval O Q true n (.Env (bind_types c.tparams θ []) bs) c.body = .Ok r →
      O.has_type Q (.Env (bind_types c.tparams θ []) bs) r c.U = true) ∧
    (tot = true → ∃ n r, eval O Q true n (.Env (bind_types c.tparams θ []) bs) c.body = .Ok r)

theorem contractsHold_iff {O : Oracle} {R : InputRead} :
    R.ContractsHold O ↔ ∀ c ∈ R.contracts, ∀ θ, c.tparams.length = θ.length →
      R.contractArgs θ = true → ContractAt O R.program R.total c θ := Iff.rfl

theorem funIn_unique {f : Id} {tps tps' ps ps' : List Id} {b b' : Expr} {Q : Program}
    (h : FunIn f tps ps b Q) (h' : FunIn f tps' ps' b' Q) : tps = tps' ∧ ps = ps' ∧ b = b' := by
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := Q
  obtain ⟨pts, r, e⟩ := h
  obtain ⟨pts', r', e'⟩ := h'
  rw [e] at e'
  simp only [Result.Ok.injEq, FunDef.FunDef.injEq] at e'
  exact ⟨e'.2.1, e'.2.2.1, e'.2.2.2.2.2⟩

theorem paramsTyped_len {O : Oracle} {Q : Program} : ∀ {ps : List Param} {vs : List Value} {env : Env},
    Inox.Lowered.ParamsTyped O Q env vs ps → vs.length = (param_ids ps).length
  | [], [], _, _ => rfl
  | .Param _ _ :: _, _ :: _, _, h => by
    simp only [Inox.Lowered.ParamsTyped] at h
    simp only [List.length_cons, param_ids, paramsTyped_len h.2]
  | [], _ :: _, _, h | .Param _ _ :: _, [], _, h => by simp [Inox.Lowered.ParamsTyped] at h

theorem apply_closure_eq {O : Oracle} {Q : Program} {ps : List Param} {b : Expr} {vs : List Value}
    {bs : List Binding} (hbs : bind_all (param_ids ps) vs = .Ok bs) (n : Int) (hn : 0 ≤ n) :
    apply O Q true (n + 1) (.ClosureV ps b (.Env [] [])) vs = eval O Q true n (.Env [] bs) b := by
  rw [apply]
  simp only [show ¬ n + 1 ≤ 0 by omega, dite_false, hbs, append_env_nil, Int.add_sub_cancel]

theorem apply_closure_ok {O : Oracle} {Q : Program} {ps : List Param} {b : Expr} {vs : List Value}
    {n : Int} {r : Value} (h : apply O Q true n (.ClosureV ps b (.Env [] [])) vs = .Ok r) :
    ∃ bs, bind_all (param_ids ps) vs = .Ok bs ∧ eval O Q true (n - 1) (.Env [] bs) b = .Ok r := by
  rw [apply] at h
  split at h
  · cases h
  · split at h
    · next bs hbs =>
      simp only [append_env_nil] at h
      exact ⟨bs, hbs, h⟩
    · cases h
    · cases h

/-- **The contract of a function of the encoded program**, without type parameters, whose body is the
encoding of that of a function of the input of the same parameters and the same result of pure types,
with refinements that encode to themselves: it holds where that of the input does. -/
theorem contract_enc (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true ∧ S.asms = false) (hTW : O.Answered)
    {c : Contract} {b' : Expr} {ks : List Kind} {k : Kind} {u0 u1 : Bool}
    (hc0 : c.tparams = []) (hfun : S.funs c.f [] = some (ks, k)) (htf : S.total c.f [] = true)
    (hfl : S.flatFns = false) (hcmp : S.cmpArgs ks = false)
    (hlS : FunIn c.f [] (param_ids c.ps) (postBody c.U c.body) Ps)
    (hlP : FunIn c.f [] (param_ids c.ps) (postBody c.U b') P)
    (hps : encParams N c.ps = c.ps) (hnb : noBagPs N c.ps = true)
    {Te0 : Nat → Ty → Prop} (hTe0 : ∀ i T, ¬ Te0 i T)
    (hpo : ParamsOver N S Te0 u0 (fun _ => none) c.ps ks)
    (hpost : RefsOver N S Te0 (fun x => ((param_ids c.ps).zip ks).lookup x) k u1 c.U)
    {totS totP : Bool} (htot : totP = true → totS = true) (hR0 : ContractAt O Ps totS c []) :
    ContractAt O P totP { c with body := b' } [] := by
  have hO := hB.sound
  obtain ⟨Tf, tparams, params, body, body', hFS, hFP, hEnc, hTf⟩ := hF.1 _ _ _ _ hfun
  obtain ⟨rfl, rfl, rfl⟩ := funIn_unique hFS hlS
  obtain ⟨-, -, rfl⟩ := funIn_unique hFP hlP
  rw [htf] at hEnc
  have hbody := (postBody_enc c.U hEnc).1
  have hT : TysAt O N Tf T0 [] [] :=
    .of hO (fun i T h => by simpa [bind_types] using hTf [] [] (by simp [hO.resolve_all]) i T h)
      (TysRel.nil N)
  have hT0 : TysAt O N Te0 T0 [] [] := .of hO (fun i T h => (hTe0 i T h).elim) (TysRel.nil N)
  have hf : Rel O P N R E T0 S (.fn ks k) (.ClosureV c.ps c.body (.Env [] []))
      (.ClosureV c.ps b' (.Env [] [])) :=
    .closure (by simp [hfl]) (fun _ => rfl) [] rfl hT (by simpa using hbody) .tupleNil rfl rfl
      hps.symm hnb (by simp [hcmp])
  have main := contract_of_rel (tot := totP = true) hB hSo hF ht hf
    (PT := fun vs => Inox.Lowered.ParamsTyped O Ps (.Env [] []) vs c.ps)
    (PT' := fun vs => Inox.Lowered.ParamsTyped O P (.Env [] []) vs c.ps)
    (T := fun vs r => ∀ bs, bind_all (param_ids c.ps) vs = .Ok bs →
      O.has_type Ps (.Env [] bs) r c.U = true)
    (T' := fun vs r => ∀ bs, bind_all (param_ids c.ps) vs = .Ok bs →
      O.has_type P (.Env [] bs) r c.U = true)
    (fun vs h => by
      have a := paramsOver_iff hB hSo hF ht hTW hT0 c.ps ks (fun _ => none) [] [] hpo
        (fun _ _ h => by cases h) vs
      exact ⟨a.1.2 h, a.2 (a.1.2 h)⟩)
    (fun vs h => by
      simp only [hc0, ContractAt, bind_types] at hR0
      obtain ⟨bs, hbs⟩ := Inox.Simplified.bind_of_length (param_ids c.ps) vs (paramsTyped_len h)
      refine ⟨fun n r hr bs' hbs' => ?_, fun htp => ?_⟩
      · obtain ⟨bs'', hbs'', e⟩ := apply_closure_ok hr
        rw [hbs'] at hbs''
        cases hbs''
        exact (hR0 vs bs' h hbs').1 _ _ e
      · obtain ⟨n, r, e⟩ := (hR0 vs bs h hbs).2 (htot htp)
        have e' := (Inox.Bridge.eval_mono_all hO (show n ≤ max n 0 by omega) c.body _).ok e
        exact ⟨max n 0 + 1, r, by rw [apply_closure_eq hbs _ (by omega)]; exact e'⟩)
    (fun vs r r' hp hr hT1 bs hbs => by
      have a := paramsOver_iff hB hSo hF ht hTW hT0 c.ps ks (fun _ => none) [] [] hpo
        (fun _ _ h => by cases h) vs
      obtain ⟨bs', hbs', hl⟩ := rel_bind (a.2 (a.1.2 hp)) hbs
      rw [hbs] at hbs'
      cases hbs'
      have b := refsOver_iff hB hSo hF ht hTW hT0 (vars := bs) (vars' := bs) hl r c.U hpost
      have h1 := hT1 bs hbs
      rw [b.2.2 h1 r' hr]
      exact b.1.1 h1)
  intro vs bs hvs hbs
  simp only [hc0, bind_types] at hvs ⊢
  have m := main vs hvs
  refine ⟨fun n r hr => ?_, fun htp => ?_⟩
  · have e := (Inox.Bridge.eval_mono_all hO (show n ≤ max n 0 by omega) b' _).ok hr
    exact m.1 (max n 0 + 1) r (by rw [apply_closure_eq hbs _ (by omega)]; exact e) bs hbs
  · obtain ⟨n, r, hr⟩ := m.2 htp
    obtain ⟨bs', hbs', e⟩ := apply_closure_ok hr
    rw [hbs] at hbs'
    cases hbs'
    exact ⟨n - 1, r, e⟩


/-! ## The checks of the contracts that the encoded input keeps -/

theorem lookup_cons_fun (y : Id) (k : Kind) (Γ : List (Id × Kind)) :
    (fun z => ((y, k) :: Γ).lookup z) = fun z => if z = y then some k else Γ.lookup z := by
  funext z
  by_cases h : z = y
  · simp [List.lookup, h]
  · simp only [List.lookup, h, ite_false, beq_eq_false_iff_ne.2 h]

theorem refsCheck_sound {C : Coverage} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot) {Γ : List (Id × Kind)} {k : Kind} :
    ∀ T, refsCheck C Γ k T = true →
      RefsOver C.names (C.sig.sig.withElems ek fa ta qt fu fl tot) (TeOf []) (fun x => Γ.lookup x) k false T
  | .RefinementType y T q, h => by
    simp only [refsCheck, Bool.and_eq_true] at h
    refine ⟨refsCheck_sound hX T h.1, ?_⟩
    have := (encodesCheck_sound h.2).move hX
    rwa [lookup_cons_fun] at this
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .TupleType _, h | .SetType _, h | .BagType _, h | .MapType _ _, h
  | .FunctionType _ _, h | .ADTType _ _, h | .PropType, h | .PiType _ _, h
  | .SigmaType _ _, h => by
    simp only [refsCheck, Bool.and_eq_true] at h
    exact ⟨pureCheck_sound h.1, kindEq_eq h.2⟩

theorem paramsCheck_sound {C : Coverage} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot) :
    ∀ (Γ : List (Id × Kind)) ps ks, paramsCheck C Γ ps ks = true →
      ParamsOver C.names (C.sig.sig.withElems ek fa ta qt fu fl tot) (TeOf []) false (fun x => Γ.lookup x) ps ks
  | _, [], [], _ => trivial
  | Γ, .Param x t :: ps, k :: ks, h => by
    simp only [paramsCheck, Bool.and_eq_true] at h
    refine ⟨refsCheck_sound hX t h.1, ?_⟩
    have := paramsCheck_sound hX ((x, k) :: Γ) ps ks h.2
    rwa [lookup_cons_fun] at this
  | _, [], _ :: _, h | _, .Param _ _ :: _, [], h => by simp [paramsCheck] at h

theorem funBodyIs_sound {Q : Program} {f : Id} {ps : List Id} {b : Expr} (h : funBodyIs Q f ps b = true) :
    FunIn f [] ps b Q := by
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := Q
  simp only [funBodyIs] at h
  split at h
  · next g tps ps' pts r b' e =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := h
    exact ⟨pts, r, by rw [e, exprEq_eq hb]⟩
  · cases h


/-- **The contracts that the encoded input keeps hold** where those of the input do: each is that of a
contract of the input (`contract_enc`). -/
theorem keepContract_holds {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot)
    (hB : Base O R0.program Re.program C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot) inv bi eq b1 b2)
    (hSo : (C.sig.sig.withElems ek fa ta qt fu fl tot).Ok)
    (hF : Funs O R0.program Re.program C.names T0 (C.sig.sig.withElems ek fa ta qt fu fl tot)) (hTW : O.Answered)
    (hR0 : R0.ContractsHold O) {c' : Contract}
    (hk : keepContract C R0 Re c' = true) : ContractAt O Re.program Re.total c' [] := by
  simp only [keepContract, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff, List.any_eq_true,
    beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨htf, has⟩, htot⟩, hc0'⟩, harg⟩, ⟨c, hc, ⟨⟨⟨⟨hf, hc0⟩, hps⟩, hU⟩, hlS⟩⟩⟩, hlP⟩, hep⟩, hnb⟩, hm⟩ := hk
  split at hm
  · next ks k hfun =>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hm
    obtain ⟨⟨⟨htf1, hcmp⟩, hpc⟩, hrc⟩ := hm
    obtain ⟨f, tps, ps, U, b⟩ := c
    obtain ⟨f', tps', ps', U', b'⟩ := c'
    simp only at hf hc0 hps hU hlS hc0' hlP hep hnb hfun htf1 hpc hrc ⊢
    cases Inox.Input.paramsEq_eq hps
    cases tyEq_eq hU
    subst hf hc0 hc0'
    have hTe0 : ∀ i T, ¬ TeOf ([] : Types) i T := fun i T h => by simp [TeOf] at h
    have hpo := paramsCheck_sound hX [] _ _ hpc
    have hn : (fun x => ([] : List (Id × Kind)).lookup x) = fun _ => none := rfl
    rw [hn] at hpo
    exact contract_enc (c := ⟨f, [], ps, U, b⟩) (b' := b') hB hSo hF ⟨htf, has⟩ hTW rfl (hX.funs _ _ _ hfun) (hX.total _ _ htf1) rfl hcmp
      (funBodyIs_sound hlS) (funBodyIs_sound hlP) (Inox.Input.paramsEq_eq hep) hnb hTe0 hpo
      (refsCheck_sound hX _ hrc) (fun h => by simpa [h] using htot) (hR0 _ hc [] rfl harg)
  · cases hm


theorem keepContract_tparams {C : Coverage} {R0 Re : InputRead} {c : Contract}
    (h : keepContract C R0 Re c = true) : c.tparams = [] := by
  simp only [keepContract, Bool.and_eq_true, List.isEmpty_iff] at h
  exact h.1.1.1.1.1.1.2

/-- **The contracts of the encoded input hold** where it keeps them all (`keepContract`) and those of
the input hold. -/
theorem contractsHold_of_keep {C : Coverage} {R0 Re : InputRead} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool}
    {qt : Nat → Bool} {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : C.sig.sig.Extends ek fa ta qt fu fl tot)
    (hB : Base O R0.program Re.program C.names R E T0 (C.sig.sig.withElems ek fa ta qt fu fl tot) inv bi eq b1 b2)
    (hSo : (C.sig.sig.withElems ek fa ta qt fu fl tot).Ok)
    (hF : Funs O R0.program Re.program C.names T0 (C.sig.sig.withElems ek fa ta qt fu fl tot)) (hTW : O.Answered)
    (hR0 : R0.ContractsHold O) (hall : Re.contracts.all (keepContract C R0 Re) = true) :
    Re.ContractsHold O := by
  intro c hc θ hl _
  have hk := List.all_eq_true.1 hall c hc
  rw [keepContract_tparams hk] at hl
  cases List.length_eq_zero_iff.1 hl.symm
  exact keepContract_holds hX hB hSo hF hTW hR0 hk

/-- Evaluation with guards in a program is the same under oracles that answer the questions about it
alike. -/
theorem eval_congr_at {O O' : Oracle} {Q : Program} (h : O.SameAt O' Q) (n : Int) (env : Env) (e : Expr) :
    eval O' Q true n env e = eval O Q true n env e := by
  rw [← eval_asmW, ← eval_asmW, feval_rest h.rest' h.rest]
  have e1 : Inox.FMono.asmW O'.answer Q = Inox.FMono.asmW O.answer Q := by
    simp only [Inox.FMono.asmW, h.answer (.assumption_holds Q _ _) rfl,
      h.answer (.assumption_fails Q _ _) rfl]
  rw [e1]

theorem paramsTyped_congr {O O' : Oracle} {Q : Program}
    (hty : ∀ env v t, O'.has_type Q env v t = O.has_type Q env v t) :
    ∀ {env : Env} {vs : List Value} {ps : List Param},
      Inox.Lowered.ParamsTyped O' Q env vs ps ↔ Inox.Lowered.ParamsTyped O Q env vs ps
  | _, [], [] => Iff.rfl
  | _, _ :: _, .Param _ _ :: _ => by
    simp only [Inox.Lowered.ParamsTyped, hty, paramsTyped_congr hty]
  | _, [], _ :: _ | _, _ :: _, [] => Iff.rfl

/-- The contracts of an input hold under oracles that answer the questions about its program alike
and give its values the same types. -/
theorem contractsHold_congr {O O' : Oracle} {R : InputRead} (h : O.SameAt O' R.program)
    (hty : ∀ env v t, O'.has_type R.program env v t = O.has_type R.program env v t)
    (hC : R.ContractsHold O) : R.ContractsHold O' := by
  intro c hc θ hl hθ vs bs hvs hbs
  have := hC c hc θ hl hθ vs bs ((paramsTyped_congr hty).1 hvs) hbs
  simp only [eval_congr_at h, hty]
  exact this

end

end Inox.BagInput
