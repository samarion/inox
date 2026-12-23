/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.ConstFns
public import Inox.EquivTrans
public import Inox.RelOracle
public import Inox.AnswersAt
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
# The oracle of the encoded program

The encoded program has functions that encode no function of the input, such as one that tells two
encodings of a bag apart. `encOracle` is the oracle that admits the encodings of the functions of the
input, and no others, at what the encoder makes of the types `G` in the encoded program. It answers the questions about the
input as the oracle that it is made from (`encOracle_sameAt`), so that a solution of the input is one
for both, and the functions of a type of `G` correspond to those of what the encoder makes of it
(`encOracle_admits`), where each function of the type has an encoding that type checks.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

section
variable (O : Oracle) (Ps P : Program) (N : Names)
  (R : Nat → Value → Value → Prop) (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (G : List (Ty × Kind)) (L : List LambdaEntry)

/-- The value encodes a function of the input of a type of `G`, which the encoder makes `t` of. -/
def EncodesFn (t : Ty) (f' : Value) : Prop :=
  ∃ T k f, (T, k) ∈ G ∧ t = encTy N T ∧ O.has_type Ps (.Env [] []) f T = true ∧
    RelE O P N R E T0 S k f f'

open Classical in
/-- The closures that `encOracle` admits: those of `EncodesFn` in the encoded program at what the encoder
makes of a type of `G`, and those of the oracle `O` elsewhere. -/
noncomputable def encAdmits (Q : Program) (t : Ty) (f' : Value) : Bool :=
  if Q = P ∧ ∃ T k, (T, k) ∈ G ∧ t = encTy N T then decide (EncodesFn O Ps P N R E T0 S G t f') else O.admits Q t f'

open Classical in
/-- The oracle of the encoded program of the lambdas `L`, which answers the questions about the input as
`O`. -/
noncomputable def encOracle : Oracle :=
  O.splice (admitting (encAdmits O Ps P N R E T0 S G) fun Q => if Q = P then L else O.lambdas Q) Ps
end

section
variable {O : Oracle} {Ps P : Program} {N : Names}
  {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {G : List (Ty × Kind)} {L : List LambdaEntry}

theorem encAdmits_closed (hR : O.Respects) : EquivClosed (encAdmits O Ps P N R E T0 S G) := by
  intro Q t v w h
  unfold encAdmits
  split
  · refine decide_eq_decide.2 ⟨?_, ?_⟩
    · rintro ⟨T, k, f, hm, ht, hf, g, hr, hE⟩
      exact ⟨T, k, f, hm, ht, hf, g, hr, Inox.Equivalent.eqv_trans hE h⟩
    · rintro ⟨T, k, f, hm, ht, hf, g, hr, hE⟩
      exact ⟨T, k, f, hm, ht, hf, g, hr, Inox.Equivalent.eqv_trans hE (Inox.Equivalent.eqv_symm h)⟩
  · have := hR.admits Q t v w
    simp only [respects_admits, h, Bool.not_true, Bool.false_or, decide_eq_true_eq] at this
    exact this

theorem encOracle_same (hO : O.Sound) : SameRest O (encOracle O Ps P N R E T0 S G L) :=
  hO.toSoundRest.same (splice_soundRest admitting_soundRest)

section
variable (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
include hO hT hR hne

theorem encOracle_answered : (encOracle O Ps P N R E T0 S G L).Answered :=
  splice_answered hO.toSoundRest admitting_soundRest hT (admitting_answered (encAdmits_closed hR))
    ⟨funext fun t => funext fun v => by simp [admitting_admits, encAdmits, hne], by simp [hne]⟩

theorem encOracle_sound : (encOracle O Ps P N R E T0 S G L).Sound :=
  (encOracle_answered hO hT hR hne).toSound (splice_soundRest admitting_soundRest)

theorem encOracle_respects : (encOracle O Ps P N R E T0 S G L).Respects :=
  splice_respects (encOracle_answered hO hT hR hne) (admitting_respects (encAdmits_closed hR))

omit hT in
theorem encOracle_extCoherent (hE : O.ExtCoherent) :
    (encOracle O Ps P N R E T0 S G L).ExtCoherent :=
  splice_extCoherent hO.toSoundRest admitting_soundRest hE
    (admitting_extCoherent (encAdmits_closed hR))
    ⟨funext fun t => funext fun v => by simp [admitting_admits, encAdmits, hne], by simp [hne]⟩

/-- The oracle of the encoded program is the oracle `O` on the input. -/
theorem encOracle_sameAt : O.SameAt (encOracle O Ps P N R E T0 S G L) Ps :=
  splice_same hO.toSoundRest admitting_soundRest hT (admitting_answered (encAdmits_closed hR))
    ⟨funext fun t => funext fun v => by simp [admitting_admits, encAdmits, hne], by simp [hne]⟩

end

open Classical in
/-- The oracle of the encoded program lists the lambdas `L` for it. -/
theorem encOracle_lambdas : (encOracle O Ps P N R E T0 S G L).lambdas P = L := by
  change (if P = P then L else O.lambdas P) = L
  simp

theorem encOracle_has_type (env : Env) (v : Value) (t : Ty) :
    (encOracle O Ps P N R E T0 S G L).has_type Ps env v t = O.has_type Ps env v t :=
  splice_answer_of (q := .has_type Ps env v t) rfl

set_option smartUnfolding false in
theorem admissible_rest {a : Program → Ty → Value → Bool} {l : Program → List LambdaEntry}
    {qa : Question → Bool} : admissible ((O.withAdmits a l).withAnswers qa) = admissible O := by
  with_unfolding_all rfl

/-- Whether a value type checks doesn't depend on the answers of the oracle. -/
theorem admissible_oracle {O' : Oracle} (hO : O.SoundRest) (hO' : O'.SoundRest) :
    admissible O = admissible O' := by
  rw [hO.eq_base_admits, hO'.eq_base_admits, admissible_rest, admissible_rest]

theorem relE_closure {ks : List Kind} {k : Kind} {f f' : Value} (hO : O.Sound)
    (h : RelE O P N R E T0 S (.fn ks k) f f') : ∃ ps b e, f' = .ClosureV ps b e := by
  obtain ⟨g, hr, hE⟩ := h
  obtain ⟨_, _, _, _, ps, b, tys, vars, -, rfl, -⟩ := rel_fn_inv hO hr
  obtain ⟨qs, c, tys2, vars2, _, rfl, -⟩ := (Inox.Equivalent.eqv_iff _ _).1 hE
  exact ⟨_, _, _, rfl⟩

open Classical in
/-- The functions of a type of `G` correspond to those of what the encoder makes of it for the
oracle of the encoded program, where the types of `G` have one kind each and don't mention the
datatype of the encoder, and each function of the type has an encoding that type checks. -/
theorem encOracle_admits (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (hG : ∀ t k k', (t, k) ∈ G → (t, k') ∈ G → k = k') (hn : ∀ t k, (t, k) ∈ G → noBag N t = true)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind} (hm : (.FunctionType ts u, .fn ks k) ∈ G)
    (he : erase (.FunctionType ts u) = .FunctionType ts u)
    (hty : S.cmpArgs ks = true → ArgTy S N (fun i T => T = T0 i) (.TupleType ts) (.tuple ks))
    (hk : ∀ b w k', constVal b = some (w, k') → u = constTy b → Rel O P N R E T0 S k w w)
    (hfwd : ∀ f, O.has_type Ps (.Env [] []) f (.FunctionType ts u) = true →
      ∃ w f', equiv_value f w = true ∧ Rel O P N R E T0 S (.fn ks k) w f' ∧
        admissible O P L (encTy N (.FunctionType ts u)) f' = true) :
    Admits (encOracle O Ps P N R E T0 S G L) Ps P N R E T0 S (.FunctionType ts u) (.fn ks k) := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hT1 := encOracle_answered (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hs := encOracle_same (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO
  have hty1 := encOracle_has_type (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) (O := O) (Ps := Ps)
  have ha := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hrel := rel_oracle hs (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S)
  have hadm : (encOracle O Ps P N R E T0 S G L).admits = encAdmits O Ps P N R E T0 S G := rfl
  have hl : (encOracle O Ps P N R E T0 S G L).lambdas P = L := encOracle_lambdas
  generalize encOracle O Ps P N R E T0 S G L = O1 at *
  have adm : ∀ f', encAdmits O Ps P N R E T0 S G P (erase (encTy N (.FunctionType ts u))) f' = true ↔
      EncodesFn O Ps P N R E T0 S G (erase (encTy N (.FunctionType ts u))) f' := fun f' => by
    unfold encAdmits
    rw [ite_eq_left ⟨rfl, _, _, hm, by rw [erase_enc, he]⟩]
    exact decide_eq_true_iff
  constructor
  · intro f' hc
    constructor
    · intro h
      unfold admitted at h
      split at h
      · next ps b e =>
        simp only [hc, Bool.true_and, Bool.or_eq_true, hadm, adm] at h
        rcases h with h | ⟨T, k', f, hm', ht, hf, hr⟩
        · obtain ⟨f, h1, h2⟩ := const_back hO1 hT1 he hty (fun b w k' h h' => hrel ▸ hk b w k' h h') h hc
          exact ⟨f, h1, h2.toE⟩
        · rw [erase_enc, he] at ht
          cases encTy_inj (hn _ _ hm) (hn _ _ hm') ht
          cases hG _ _ _ hm hm'
          exact ⟨f, by rw [hty1]; exact hf, by unfold RelE; rw [← hrel]; exact hr⟩
      · simp at h
    · rintro ⟨f, hf, hr⟩
      obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
      unfold admitted
      simp only [hc, Bool.true_and, Bool.or_eq_true, hadm, adm]
      refine .inr ⟨_, _, f, hm, by rw [erase_enc, he], by rw [← hty1]; exact hf, ?_⟩
      unfold RelE at hr ⊢
      rw [hrel]; exact hr
  · intro f hf
    rw [hty1] at hf
    obtain ⟨w, f', e, h1, h2⟩ := hfwd f hf
    exact ⟨w, f', e, by rw [← hrel]; exact h1, by rw [← ha, hl]; exact h2⟩

end

end Inox.Encoded
