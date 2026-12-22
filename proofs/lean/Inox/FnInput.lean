/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Input
import Inox.FnApply

/-!
# The types of functions that the quantifiers of an input range over

`Coverage.encoded` assumes of the types of quantified parameters whose typing need not be determined in
the input that their values relate to those of what the encoder makes of them (`OneWay`).
`Coverage.oneWay` proves it for a coverage of a certificate from `fnsCheck`, where the encoded program
admits the functions that encode one of the input, and no others (`Admits`).
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Typing

theorem bagsOfCheck_sound {Te : Types} {own : List Nat} {ok : Nat → Prop} (h : ∀ i ∈ own, ok i) :
    ∀ (n : Nat) {t : Ty}, sizeOf t < n → bagsOfCheck Te own t = true →
      BagsOf (fun A => ∀ i, TeOf Te i A → ok i) t
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, hn, hc => by
    unfold bagsOfCheck at hc
    unfold BagsOf
    split at hc
    · intro i hi
      have := List.all_eq_true.1 hc _ hi
      simp only [Bool.or_eq_true, List.contains_iff_mem] at this
      rcases this with h1 | h1
      · rw [tyNe_self] at h1; cases h1
      · exact h _ h1
    · exact bagsOfCheck_sound h n (by simp at hn; omega) hc
    · exact bagsOfCheck_sound h n (by simp at hn; omega) hc
    · simp only [Bool.and_eq_true] at hc
      exact ⟨bagsOfCheck_sound h n (by simp at hn; omega) hc.1,
        bagsOfCheck_sound h n (by simp at hn; omega) hc.2⟩
    · trivial
    · simp only [Bool.and_eq_true] at hc
      exact ⟨bagsOfCheck_sound h n (by simp at hn; omega) hc.1,
        bagsOfCheck_sound h n (by simp at hn; omega) hc.2⟩
    · trivial

theorem fnTyCheck_sound {N : Names} {S : CSig} {Te : Types} {own : List Nat} {ok : Nat → Prop}
    (h : ∀ i ∈ own, ok i) : ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n →
      fnTyCheck N S Te own t k = true → FnTy S.sig N (TeOf Te) (fun A => ∀ i, TeOf Te i A → ok i) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [fnTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      exact .base (argTyCheck_sound _ (Nat.lt_succ_self _) hc.1)
        (bagsOfCheck_sound h _ (Nat.lt_succ_self _) hc.2)
    · split at hc
      · simp only [Bool.and_eq_true] at hc
        exact .fn (fnTyCheck_sound h n (by simp at hn ⊢; omega) hc.1)
          (fnTyCheck_sound h n (by simp at hn; omega) hc.2)
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (fnTyCheck_sound h n (by simp at hn; omega) hc.1)
          (fnTyCheck_sound h n (by simp at hn ⊢; omega) hc.2)
      · cases hc

/-- The values of the types of quantified parameters whose typing need not be determined in the input
relate to those of what the encoder makes of these types, where the values of the elements `C.own` of
bags are of their types and the encoded program admits the encodings of functions of the input. -/
theorem Coverage.oneWay {C : Coverage} (hC : C.Ok) {O : Oracle} {Ps P : Program}
    {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    {Ko : Value → Prop} {inv bi eq b1 b2 : Id}
    (hB : Base O Ps P C.names R E T0 Ko C.sig.sig inv bi eq b1 b2) (hF : C.FunsIn O Ps P T0)
    (hR : Inox.FEquivalent.FRespects noGraph O P) (hs : FnTyping.SameFns Ps P)
    (he : ∀ i, C.sig.sig.quant i = true → ∀ v v', R i v v' →
      O.has_type Ps (.Env [] []) v (T0 i) = true →
        O.has_type P (.Env [] []) v' (encTy C.names (T0 i)) = true)
    (how : ∀ i ∈ C.own, Owned O P C.names R T0 i)
    (ha : ∀ (Te : Nat → Ty → Prop) (tys tys' : List TypeBinding), TysAt O C.names Te T0 tys tys' →
      ∀ ts u ks k, FnTy C.sig.sig C.names Te (fun A => ∀ i, Te i A → Owned O P C.names R T0 i)
          (.FunctionType ts u) (.fn ks k) →
        Admits O Ps P C.names R E T0 Ko C.sig.sig (O.resolve tys (.FunctionType ts u)) (.fn ks k)) :
    OneWay O Ps P C.names R E T0 Ko C.sig.sig := by
  rintro Te k t t' ⟨L, hm, rfl⟩ tys tys' hT
  have h := List.all_eq_true.1 hC.2.2.2.2 _ hm
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨htot, he1⟩, he2⟩, hty⟩ := h
  cases tyEq_eq he2
  have hFn := C.funs hC hF
  exact fnTy_fwd hB hR hT (fnTy_alike hB hR.oracle (sigOk_sound hC.1) hFn.2.2.2 hs hT he
    (fun _ _ _ _ hr => apply_alike hB (sigOk_sound hC.1) hFn htot rfl hr)
    (fnTyCheck_sound how _ (Nat.lt_succ_self _) hty) (ha _ _ _ hT) (tyEq_eq he1))

end Inox.Input
