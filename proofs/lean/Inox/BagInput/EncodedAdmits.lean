/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.BagInput.CapturedLams
public import Inox.Joined.Read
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
# The oracle of the encoded program admits the closures of its lambdas

`AdmitsCtx` says that an oracle admits the closures of the lambdas `es` of a program, of integer and
Boolean parameters and with a result of integers or Booleans under refinements, whose captured values
are typed at the types that the entries give them (`CtxTyped`), wherever they are admissible and Inox
types their applications. `encOracle_admitsCtx` proves it of the oracle of an encoded program, where
`capLamsCheck` holds, and `encOracle_admitsLams` gives `Oracle.AdmitsLams` from it, whose captured values
are typed as `CapsTypedAt` says (`ctxTyped_of_capsTypedAt`). At what the encoder makes of the types of `G`, that oracle admits only encodings:
each closure encodes one of a lambda of the input (`capLamsCheck_sound`, `encOracle_closure`), where the
closures of that lambda are admitted in the input. At every other type it admits what `O` admits.
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-- The oracle admits in `P` the closures of the lambdas `es` of integer and Boolean parameters whose
captured values are of the types of the entries, at types of function values with the types of their
parameters and a result of integers or Booleans, wherever they are admissible and Inox types their
applications in every environment without types. -/
def AdmitsCtx (O : Oracle) (P : Program) (es : List LamEntry) : Prop :=
  ∀ ps b ctx, (ps, b, ctx) ∈ es → ∀ (vs : List Binding) (Ts : List Ty) (U : Ty),
    (∀ T ∈ param_types ps, intOrBool T = true) → intOrBool (Inox.Joined.baseTy U) = true → CtxTyped O P ctx ps b vs →
    erase_all (param_types ps) = erase_all Ts →
    admissible O P (O.lambdas P) (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true →
    (∀ E, O.function_has_type P (.Env [] E) (.ClosureV ps b (.Env [] vs)) (erase_all Ts)
      (erase U) = true) →
    (∀ E, O.function_terminates P (.Env [] E) (.ClosureV ps b (.Env [] vs)) (erase_all Ts) = true) →
    admitted O P (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) = true

theorem erase_ib' {U : Ty} (hU : intOrBool U = true) : erase U = U := by
  cases U <;> simp_all [intOrBool, erase]

theorem erase_all_ib' : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [erase_all, erase_ib' (h T List.mem_cons_self),
      erase_all_ib' fun U hU => h U (List.mem_cons_of_mem _ hU)]

theorem erase_baseTy : ∀ (U : Ty), erase U = erase (Inox.Joined.baseTy U)
  | .RefinementType _ U _ => by simp only [erase, baseTy]; exact erase_baseTy U
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .ADTType _ _ | .FunctionType _ _ | .PiType _ _ | .SigmaType _ _ | .PropType => rfl

theorem admissible_erase {O : Oracle} {P : Program} {L : List LambdaEntry} {t u : Ty} {v : Value}
    (h : erase t = erase u) : admissible O P L t v = admissible O P L u v := by
  unfold admissible; rw [h]

section
variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S0 : Sig}
  {G : List (Ty × Kind)} {L : List LambdaEntry}

theorem encOracle_admits_eq :
    (encOracle O Ps P N R E T0 S0 G L).admits = encAdmits O Ps P N R E T0 S0 G := rfl

/-- The oracle of the encoded program admits in the input what `O` admits. -/
theorem encOracle_admitted_Ps (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (t : Ty) (v : Value) :
    admitted (encOracle O Ps P N R E T0 S0 G L) Ps t v = admitted O Ps t v := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO hT hR hne
  have hl : (encOracle O Ps P N R E T0 S0 G L).lambdas Ps = O.lambdas Ps := by
    simp [encOracle, Oracle.splice, Oracle.withAnswers, hne]
  have ha : (encOracle O Ps P N R E T0 S0 G L).admits Ps (erase t) v = O.admits Ps (erase t) v := by
    rw [encOracle_admits_eq, encAdmits, ite_eq_right (fun h => hne h.1)]
  unfold admitted
  rw [hl, ← admissible_oracle hO.toSoundRest hO1.toSoundRest, ha]

/-- **The oracle of the encoded program admits the closures of its lambdas** whose captured values are
typed, where `capLamsCheck` holds of them, the types of `G` whose encodings are types of functions of
integers and Booleans are those types at their kinds, the closures of the lambdas of the input are
admitted in the input where their captured values are of the types of the input (`hin`), and `O`
admits in the encoded program the closures of the lambdas at the other types (`hP`). -/
theorem encOracle_admitsCtx (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (hs : FnTyping.SameFns Ps P)
    (ha : ∀ ks k f f', Rel (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 (.fn ks k) f f' →
      FnTyping.ApplyBack (encOracle O Ps P N R E T0 S0 G L) Ps P
        (fun vs vs' => Rel (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 (.tuple ks) (.TupleV vs)
          (.TupleV vs'))
        (Rel (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 k) f f')
    {S : CSig} (hS : S.sig.Grows S0) {Te : Types} {g : List (Id × Kind) → Expr → Kind}
    {lams : List (List Param × Expr)} {es : List LamEntry} (hc : capLamsCheck Ps N S Te g lams G es = true)
    (hG : ∀ T k, (T, k) ∈ G → ∀ ts u, encTy N T = .FunctionType ts u → (∀ t ∈ ts, intOrBool t = true) →
      intOrBool u = true → T = .FunctionType ts u ∧ k = .fn (ts.map ibKind) (ibKind u))
    (hA : ∀ t k, (t, k) ∈ G → Admits (encOracle O Ps P N R E T0 S0 G L) Ps P N R E T0 S0 t k)
    (hTy : TysAt O N (TeOf Te) T0 [] [])
    (hArg : ∀ ts : List Ty, (∀ t ∈ ts, intOrBool t = true) → S0.cmpArgs (ts.map ibKind) = true →
      ArgTy S0 N (fun i T => T = T0 i) (.TupleType ts) (.tuple (ts.map ibKind)))
    (hin : ∀ ps b ctx ps' b', (ps', b', ctx) ∈ es → (ps, b) ∈ lams → ∀ u, intOrBool u = true →
      (.FunctionType (param_types ps) u, .fn ((param_types ps).map ibKind) (ibKind u)) ∈ G →
      lamBodyTy Ps ps b (capCtx N G (.Lambda ps b) ctx) = some (erase u) →
      capsWf ps b (capCtx N G (.Lambda ps b) ctx) = true → ∀ vars,
      (∀ x kx, (capKinds N G ctx).lookup x = some kx → occurs_free x (.Lambda ps b) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ CapQ O Ps N G ctx x v) →
      admitted O Ps (.FunctionType (param_types ps) u) (.ClosureV ps b (.Env [] vars)) = true)
    (hP : ∀ ps b ctx, (ps, b, ctx) ∈ es → ∀ t vs, (¬ ∃ T k, (T, k) ∈ G ∧ t = encTy N T) →
      O.admits P t (.ClosureV ps b (.Env [] vs)) = true) :
    AdmitsCtx (encOracle O Ps P N R E T0 S0 G L) P es := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO hT hR hne
  have hT1 := encOracle_answered (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO hT hR hne
  have hrel := rel_oracle (encOracle_same (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0)
  intro ps' b' ctx hmem vs Ts U hps hU hct herA hadmis h1 h2
  have hte : erase_all (param_types ps') = param_types ps' := erase_all_ib' hps
  have hTs : erase_all Ts = param_types ps' := herA.symm.trans hte
  have heU : erase U = Inox.Joined.baseTy U := (erase_baseTy U).trans (erase_ib' hU)
  have hfe : erase (.FunctionType Ts U) = .FunctionType (param_types ps') (Inox.Joined.baseTy U) := by
    simp only [erase, hTs, heU]
  by_cases hGt : ∃ T k, (T, k) ∈ G ∧ erase (.FunctionType Ts U) = encTy N T
  · obtain ⟨T, k, hTk, heT⟩ := hGt
    obtain ⟨rfl, rfl⟩ := hG T k hTk _ _ (heT.symm.trans hfe) hps hU
    obtain ⟨ps, b, hl, hpt, hty, hwf, henc, hcap⟩ :=
      capLamsCheck_sound (O := encOracle O Ps P N R E T0 S0 G L) (Ps := Ps) (P := P) (R := R) (E := E)
        (T0 := T0) hO1 hT1 hS hc hmem hps hU hTk
    have hcap := hcap hA vs hct
    have hef : erase (Ty.FunctionType Ts U) = erase (.FunctionType (param_types ps') (Inox.Joined.baseTy U)) := by
      rw [hfe]; simp only [erase, hte, erase_ib' hU]
    rw [admitted_erase hef]
    refine encOracle_closure hO hT hR hne hs ha hps hU hTk henc hTy hpt (hArg _ hps)
      (Q := CapQ O Ps N G ctx) (fun x kx hx hf => ?_) (fun vars hq => ?_) ?_ ?_ ?_
    · obtain ⟨v, v', h1, ⟨T, t, k, e1, e2, e3⟩, w, hw, e⟩ := hcap x kx hx hf
      refine ⟨v, v', h1, ⟨T, t, k, e1, e2, ?_⟩, w, hrel ▸ hw, e⟩
      rwa [encOracle_has_type] at e3
    · rw [encOracle_admitted_Ps hO hT hR hne, ← hpt]
      exact hin ps b ctx ps' b' hmem hl _ hU (by rw [hpt]; exact hTk) hty hwf vars hq
    · simpa only [hTs, heU] using h1 []
    · simpa only [hTs] using h2 []
    · rw [← admissible_erase hef]
      rwa [encOracle_lambdas] at hadmis
  · unfold admitted
    simp only [hadmis, Bool.true_and, Bool.or_eq_true]
    right
    rw [encOracle_admits_eq, encAdmits, ite_eq_right (fun h => hGt h.2)]
    exact hP ps' b' ctx hmem _ vs fun h => hGt h
/-- Captured values typed as `CapsTypedAt` says are of the erasures of their types. -/
theorem ctxTyped_of_capsTypedAt (hO : O.Sound) {Q : Program} {ctx ps : List Param} {b : Expr}
    {vs : List Binding} (h : CapsTypedAt O Q ctx ps b vs) : CtxTyped O Q ctx ps b vs := fun x hx => by
  obtain ⟨T, w, h1, h2, h3⟩ := h x hx
  refine ⟨T, w, h1, h2, ?_⟩
  rcases h3 with ⟨he, i, rfl⟩ | ⟨-, hf⟩
  · rw [he]; exact hO.int_typed
  · exact hf []

/-- **The oracle of the encoded program admits the closures of its lambdas** (`Oracle.AdmitsLams`), under
the hypotheses of `encOracle_admitsCtx`. -/
theorem encOracle_admitsLams (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (hs : FnTyping.SameFns Ps P)
    (ha : ∀ ks k f f', Rel (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 (.fn ks k) f f' →
      FnTyping.ApplyBack (encOracle O Ps P N R E T0 S0 G L) Ps P
        (fun vs vs' => Rel (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 (.tuple ks) (.TupleV vs)
          (.TupleV vs'))
        (Rel (encOracle O Ps P N R E T0 S0 G L) P N R E T0 S0 k) f f')
    {S : CSig} (hS : S.sig.Grows S0) {Te : Types} {g : List (Id × Kind) → Expr → Kind}
    {lams : List (List Param × Expr)} {es : List LamEntry} (hc : capLamsCheck Ps N S Te g lams G es = true)
    (hG : ∀ T k, (T, k) ∈ G → ∀ ts u, encTy N T = .FunctionType ts u → (∀ t ∈ ts, intOrBool t = true) →
      intOrBool u = true → T = .FunctionType ts u ∧ k = .fn (ts.map ibKind) (ibKind u))
    (hA : ∀ t k, (t, k) ∈ G → Admits (encOracle O Ps P N R E T0 S0 G L) Ps P N R E T0 S0 t k)
    (hTy : TysAt O N (TeOf Te) T0 [] [])
    (hArg : ∀ ts : List Ty, (∀ t ∈ ts, intOrBool t = true) → S0.cmpArgs (ts.map ibKind) = true →
      ArgTy S0 N (fun i T => T = T0 i) (.TupleType ts) (.tuple (ts.map ibKind)))
    (hin : ∀ ps b ctx ps' b', (ps', b', ctx) ∈ es → (ps, b) ∈ lams → ∀ u, intOrBool u = true →
      (.FunctionType (param_types ps) u, .fn ((param_types ps).map ibKind) (ibKind u)) ∈ G →
      lamBodyTy Ps ps b (capCtx N G (.Lambda ps b) ctx) = some (erase u) →
      capsWf ps b (capCtx N G (.Lambda ps b) ctx) = true → ∀ vars,
      (∀ x kx, (capKinds N G ctx).lookup x = some kx → occurs_free x (.Lambda ps b) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ CapQ O Ps N G ctx x v) →
      admitted O Ps (.FunctionType (param_types ps) u) (.ClosureV ps b (.Env [] vars)) = true)
    (hP : ∀ ps b ctx, (ps, b, ctx) ∈ es → ∀ t vs, (¬ ∃ T k, (T, k) ∈ G ∧ t = encTy N T) →
      O.admits P t (.ClosureV ps b (.Env [] vs)) = true) :
    (encOracle O Ps P N R E T0 S0 G L).AdmitsLams P es := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S0) (G := G) (L := L) hO hT hR hne
  intro ps b ctx hm vs Ts U hps hU hct
  exact encOracle_admitsCtx hO hT hR hne hs ha hS hc hG hA hTy hArg hin hP ps b ctx hm vs Ts U hps hU
    (ctxTyped_of_capsTypedAt hO1 hct)

end

end Inox.BagInput
