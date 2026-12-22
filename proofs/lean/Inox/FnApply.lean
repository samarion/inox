/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.PairTyping
import Inox.WithAsm

/-!
# The values of functions that relate

Where a function of the input has a value, a function of the encoded program that it relates to has
one at arguments that relate, and these values relate (`rel_apply`). Where the bodies of functions
have values in the input wherever their encodings do (`S.totalFns`), the converse holds
(`rel_apply_back`). `apply_alike` states both for the answers of the typing of functions.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

section
variable {A A' A2 : Asm} {O : Oracle} {Ps P : Program} {N : Names}
  {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
  {Ko : Value → Prop} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values that the variables of a closure and its parameters have relate. -/
theorem rel_body_vars {Γ0 : List (Id × Kind)} {ids : List Id} {ks : List Kind}
    {vars vars' bs bs' : List Binding} {cvs cvs' : List Value}
    (hr : Rel O P N R E T0 Ko S (.tuple (Γ0.map Prod.snd)) (.TupleV cvs) (.TupleV cvs'))
    (hv : (Γ0.map Prod.fst).map (lookup_var vars) = cvs.map Result.Ok)
    (hv' : (Γ0.map Prod.fst).map (lookup_var vars') = cvs'.map Result.Ok)
    (hl : ∀ x k, (ids.zip ks).lookup x = some k → ∃ u u',
      lookup_var (append_env bs vars) x = .Ok u ∧ lookup_var (append_env bs' vars') x = .Ok u' ∧
        Rel O P N R E T0 Ko S k u u')
    (hn : ∀ x, (ids.zip ks).lookup x = none →
      lookup_var (append_env bs vars) x = lookup_var vars x ∧
        lookup_var (append_env bs' vars') x = lookup_var vars' x) :
    ∀ x k, (ids.zip ks ++ Γ0).lookup x = some k → ∃ u u',
      lookup_var (append_env bs vars) x = .Ok u ∧ lookup_var (append_env bs' vars') x = .Ok u' ∧
        Rel O P N R E T0 Ko S k u u' := by
  intro x kx hx
  simp only [List.lookup_append] at hx
  rcases Option.or_eq_some_iff.mp hx with hz | ⟨hz, hx⟩
  · exact hl x _ hz
  · obtain ⟨u, u', h1, h2, h3⟩ := rel_lookups hr hv hv' x kx hx
    obtain ⟨g1, g2⟩ := hn x hz
    exact ⟨u, u', by rw [g1, h1], by rw [g2, h2], h3⟩

/-- A function has a value where one that it relates to has, and both values relate. -/
theorem rel_apply (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd true A A2 O Ps P N R E T0 Ko S)
    (ht : S.totalFns = true) {ks : List Kind} {k : Kind} {f f' : Value} {vs vs' : List Value}
    (hf : Rel O P N R E T0 Ko S (.fn ks k) f f')
    (hR : Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs')) {n : Int} {v : Value}
    (hv : fapplyA A noGraph O Ps n f vs = .Ok v) :
    ∃ (v' : Value) (m : Int), Rel O P N R E T0 Ko S k v v' ∧
      ∀ m' : Int, m ≤ m' → fapplyA A2 noGraph O P m' f' vs' = .Ok v' := by
  cases hf with
  | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
      hv1 hv2 =>
  rw [fapplyA] at hv
  by_cases hf0 : n ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv
    cases hv
  · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv
    split at hv
    · next bs hbs =>
      obtain ⟨bs', hbs', hl, hn⟩ := rel_bind_app vars vars' hR hbs
      obtain ⟨v', m, -, hRv, e⟩ :=
        (encodes_both hB hSo hF hA.1 hA.2.2 hA.2.1 (n - 1).toNat hb fun _ => hcb ht).1
          (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
          (by simpa [env_types] using hTc) (rel_body_vars hr hv1 hv2 hl hn) (n - 1)
          (Int.self_le_toNat _) v hv
      refine ⟨v', max (m + 1) 1, hRv, fun m' hm => ?_⟩
      rw [fapplyA, dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [← hp, hbs']
      exact e (m' - 1) (by omega)
    · cases hv
    · cases hv

/-- A function has a value where one that relates to it has. -/
theorem rel_apply_back (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (hA : AsmFwd true A A2 O Ps P N R E T0 Ko S) (hle : A'.Le A2)
    (hA' : AsmBack true A A' O P N R E T0 Ko S) (ht : S.totalFns = true) {ks : List Kind}
    {k : Kind} {f f' : Value} {vs vs' : List Value} (hf : Rel O P N R E T0 Ko S (.fn ks k) f f')
    (hR : Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs')) {n : Int} {v' : Value}
    (hv' : fapplyA A' noGraph O P n f' vs' = .Ok v') :
    ∃ v, fapplyA A noGraph O Ps n f vs = .Ok v ∧ Rel O P N R E T0 Ko S k v v' := by
  have hf0' := hf
  cases hf with
  | @closure Tc cb ub hub hcb Γ0 ps ps' body body' ks k tys tys' vars vars' cvs cvs' hp hTc hb hr
      hv1 hv2 =>
  have hv0 := hv'
  rw [fapplyA] at hv'
  by_cases hf0 : n ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf0)] at hv'
    cases hv'
  · rw [dite_eq_right_of_eq_false (eq_false hf0)] at hv'
    split at hv'
    · next bs' hbs' =>
      obtain ⟨bs, hbs⟩ := bind_all_of_len (ps := param_ids ps) (vs := vs)
        (by rw [hp, bind_all_len hbs', rel_tuple_len hR])
      obtain ⟨bs'', hbs'', hl, hn⟩ := rel_bind_app vars vars' hR hbs
      rw [hp, hbs'] at hbs''
      cases hbs''
      obtain ⟨v, ev⟩ := (encodes_back hB hSo hF hA hle hA' (n - 1).toNat hb
          ⟨.inr (hcb ht), fun _ => hcb ht⟩).1
        (Env.Env tys (append_env bs vars)) (Env.Env tys' (append_env bs' vars'))
        (by simpa [env_types] using hTc) (rel_body_vars hr hv1 hv2 hl hn) (n - 1)
        (Int.self_le_toNat _) v' hv'
      have e : fapplyA A noGraph O Ps n (.ClosureV ps body (.Env tys vars)) vs = .Ok v := by
        rw [fapplyA, dite_eq_right_of_eq_false (eq_false hf0)]
        simp only [hbs]
        exact ev
      obtain ⟨v2, m, hRv, e2⟩ := rel_apply hB hSo hF hA ht hf0' hR e
      have h1 := e2 (max m n) (by omega)
      have h2 := Inox.FMono.fapply_mono_allA (G := noGraph) (P := P) hB.sound hle
        (show n ≤ max m n by omega) (.ClosureV ps' body' (.Env tys' vars')) vs'
      rw [h1, hv0] at h2
      have h2 := h2.resolve_left nofun
      cases h2
      exact ⟨v, e, hRv⟩
    · cases hv'
    · cases hv'

/-- Guarded application with the answers `qa` is `fapplyA` with the assignment of `qa`. -/
theorem fapply_with (qa : Question → Bool) (Q : Program) (n : Int) (f : Value) (vs : List Value) :
    fapplyA (Inox.FMono.asmW qa Q) noGraph O Q n f vs = apply_with O qa Q true n f vs := by
  rw [fapplyA.eq_def, apply_with.eq_def]
  cases f <;> try rfl
  rename_i ps b e
  cases e
  simp only [Inox.FMono.feval_with]
  rfl

/-- Functions that relate have values that relate, for the answers of the typing of functions,
where the bodies of functions have no assumptions of propositions. -/
theorem apply_alike (hB : Base O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hF : Funs O Ps P N T0 S) (ht : S.totalFns = true) (hs : S.asms = false) {ks : List Kind}
    {k : Kind} {f f' : Value} (hf : Rel O P N R E T0 Ko S (.fn ks k) f f') :
    FnTyping.ApplyAlike O Ps P
      (fun vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (Rel O P N R E T0 Ko S k) f f' := by
  have fwd : ∀ qa qa', AsmFwd true (Inox.FMono.asmW qa Ps) (Inox.FMono.asmW qa' P)
      O Ps P N R E T0 Ko S := by
    intro qa qa'
    refine ⟨?_, ?_, ?_⟩
    · intros; simp_all [Inox.FMono.asmW]
    · intro h; simp [hs] at h
    · intro h; simp at h
  have back : ∀ qa qa', AsmBack true (Inox.FMono.asmW qa Ps) (Inox.FMono.asmW qa' P)
      O P N R E T0 Ko S := by
    intro qa qa'
    refine ⟨?_, ?_⟩
    · intros; simp_all [Inox.FMono.asmW]
    · intro h; simp [hs] at h
  refine ⟨fun vs vs' hR n r e qa _ => ?_, fun vs vs' hR qa _ n r' e => ?_⟩
  · rw [← fapply_with] at e
    obtain ⟨r', m, hr, e'⟩ := rel_apply hB hSo hF (fwd _ qa) ht hf hR e
    exact ⟨m, r', by rw [← fapply_with]; exact e' m (Int.le_refl _), hr⟩
  · rw [← fapply_with] at e
    obtain ⟨r, e', hr⟩ := rel_apply_back hB hSo hF (fwd O.hopeful qa) (.refl _)
      (back O.hopeful qa) ht hf hR e
    exact ⟨n, r, by rw [← fapply_with]; exact e', hr⟩

end

end Inox.Encoded
