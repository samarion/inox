/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.LamEncOf
import Inox.Joined.TypeOfBridge

/-!
# A computable check of the lambdas of the input against a certificate

`lamsCheckC` is `lamsCheck` at `K_of C`, with the type of the body from `tcE` and the kinds from
`pkind`, so that the certificate can run it. `lamsCheckC_sound` gives `lamsCheck` from it, and
`lamEnc_ofC` the encodings of the closures of the lambdas.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- `lamCheck` at `K_of C`, computed: the type of the body by `tcE`, the kinds by `pkind`. -/
def lamCheckC (C : Coverage) (S : CSig) (g : List (Id × Kind) → Expr → Kind) (P : Program)
    (gt : List Instance) (Le : List LambdaEntry) (ps : List Param) (b : Expr) (ctx : List Param)
    (c : LamCert) : Bool :=
  match P with
  | .Program _ cs ss _ _ _ =>
    match tcE cs ss (instL gt) (ctxL c.sub) (ctxL (append_params (zip_params (param_ids ps)
        (erase_all (subst_types c.sub (param_types ps)))) (entryCtxS c.sub ctx))) b with
    | some U =>
      match pkind C [] (.FunctionType (erase_all (subst_types c.sub (param_types ps))) U) with
      | some (.fn ks k) =>
        encodesCheck C.names S C.elems g c.cl c.ctx (.Lambda ps b) (.Lambda c.ps' c.body') (.fn ks k) c.u &&
          c.ctx.all (fun p => match ctx_type (entryCtxS c.sub ctx) p.1 with
            | some t => match pkind C [] t with
              | some k => kindEq k p.2
              | none => false
            | none => false) &&
          !S.sig.cmpArgs ks && mem_lambda c.ps' c.body' (encParams C.names ctx) Le
      | _ => false
    | none => true

/-- `lamsCheck` at `K_of C`, computed. -/
def lamsCheckC (C : Coverage) (S : CSig) (g : List (Id × Kind) → Expr → Kind) (P : Program)
    (gt : List Instance) (Le : List LambdaEntry) (Cc : List (LambdaEntry × LamCert)) : Bool :=
  Cc.all fun p => match p.1 with
    | .LambdaEntry ps b ctx => lamCheckC C S g P gt Le ps b ctx p.2

theorem lamCheckC_sound {C : Coverage} {S : CSig} {g : List (Id × Kind) → Expr → Kind} {P : Program}
    {gt : List Instance} {Le : List LambdaEntry} {ps : List Param} {b : Expr} {ctx : List Param}
    {c : LamCert} (h : lamCheckC C S g P gt Le ps b ctx c = true) :
    lamCheck C.names S C.elems g (K_of C) P gt Le ps b ctx c = true := by
  cases P with
  | Program fs cs ss is eqs x =>
  simp only [lamCheckC] at h
  simp only [lamCheck]
  rw [type_of_eq fs cs ss is eqs x gt (sizeOf b + 1) b (by omega)]
  split at h
  · rename_i U hU
    rw [hU]
    split at h
    · rename_i ks k hk
      have hk' := pkind_kind C _ _ hk
      simp only [Encoded.kindOf, Kind.fn.injEq] at hk'
      obtain ⟨hks, -⟩ := hk'
      simp only [Encoded.kindOf] at hk ⊢
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
      obtain ⟨⟨⟨he, hc⟩, hcmp⟩, hm⟩ := h
      have hfn : Kind.fn (kindsOf (K_of C) (erase_all (subst_types c.sub (param_types ps))))
          (Encoded.kindOf (K_of C) U) = .fn ks k := by
        have := pkind_kind C _ _ hk
        simpa only [Encoded.kindOf] using this
      refine ⟨⟨⟨by rw [hfn]; exact he, ?_⟩, by rw [hks]; exact hcmp⟩, hm⟩
      refine List.all_eq_true.2 fun p hp => ?_
      have := List.all_eq_true.1 hc p hp
      split at this
      · rename_i t ht
        rw [ht]
        split at this
        · rename_i k' hk''
          simp only
          rw [pkind_kind C _ _ hk'']; exact this
        · cases this
      · cases this
    · cases h
  · rename_i hU
    rw [hU]

theorem lamsCheckC_sound {C : Coverage} {S : CSig} {g : List (Id × Kind) → Expr → Kind} {P : Program}
    {gt : List Instance} {Le : List LambdaEntry} {Cc : List (LambdaEntry × LamCert)}
    (h : lamsCheckC C S g P gt Le Cc = true) :
    lamsCheck C.names S C.elems g (K_of C) P gt Le Cc = true := by
  simp only [lamsCheckC, lamsCheck, List.all_eq_true] at h ⊢
  intro p hp
  have := h p hp
  split at this
  rename_i ps b ctx _
  simp only [*]
  exact lamCheckC_sound this

end Inox.BagInput
