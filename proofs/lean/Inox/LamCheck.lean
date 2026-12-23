/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ValueEncodes
import Inox.EncodesCheck

/-!
# The encodings of the lambdas of the input, from a check

`lamsCheck` checks, for each entry `(ps, b, ctx)` of the lambdas `L` of the input, an entry of a
certificate: the encoded lambda `.Lambda ps' b'`, the context `Γ` of its `Encodes` derivation and
its flags. The check runs `encodesCheck` at the kind of the type of the closures of the entry, asks
that `Γ` give the captured variables the kinds of their types in the entry's context, that the
arguments have no comparisons (`S.cmpArgs`), and that the encoded program's lambdas `Le` list the
encoded lambda with the encoded context.

`lamsCheck_sound` gives `LamEnc` for the closures without type bindings, with `QLe Le`: the
encoded entry is one of `Le`. With `Le` the lambdas of the encoded program, its closures of the
encoded lambdas check there by the entry.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Input

/-- What a certificate gives for an entry of the lambdas: the encoded parameters and body, the
context of the derivation, and the flags `cl` and `u` of `Encodes`. -/
structure LamCert where
  ps' : List Param
  body' : Expr
  ctx : List (Id × Kind)
  cl : Bool
  u : Bool

/-- The context in which `value_checks` checks the captured values of a closure without type
bindings of an entry. -/
abbrev entryCtx0 (ctx : List Param) : List Param :=
  zip_params (param_ids ctx) (subst_params [] ctx)

theorem entryCtx_nil (O : Oracle) (ctx : List Param) : entryCtx O [] ctx = entryCtx0 ctx := rfl

/-- The encoded entries of the encoded program are those of `Le`, with the encoded context, and the
closures keep their (empty) type bindings. -/
def QLe (N : Names) (Le : List LambdaEntry) (_ps : List Param) (_b : Expr) (ctx : List Param)
    (tys : List TypeBinding) (ps' : List Param) (b' : Expr) (tys' : List TypeBinding) : Prop :=
  tys' = encTBs N tys ∧ mem_lambda ps' b' (encParams N ctx) Le = true

/-- The check of one entry of the lambdas against its entry of the certificate. -/
noncomputable def lamCheck (N : Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind) (K : EncCfg)
    (P : Program) (gt : List Instance) (Le : List LambdaEntry) (ps : List Param) (b : Expr)
    (ctx : List Param) (c : LamCert) : Bool :=
  match type_of P gt [] (append_params (zip_params (param_ids ps)
      (erase_all (subst_types [] (param_types ps)))) (entryCtx0 ctx)) b with
  | some U =>
    encodesCheck N S Te g c.cl c.ctx (.Lambda ps b) (.Lambda c.ps' c.body')
        (kindOf K (.FunctionType (erase_all (subst_types [] (param_types ps))) U)) c.u &&
      c.ctx.all (fun p => match ctx_type (entryCtx0 ctx) p.1 with
        | some t => kindEq (kindOf K t) p.2
        | none => false) &&
      !S.sig.cmpArgs (kindsOf K (erase_all (subst_types [] (param_types ps)))) &&
      mem_lambda c.ps' c.body' (encParams N ctx) Le
  | none => true

open Classical in
/-- The check of the lambdas `L` against the entries of a certificate. -/
noncomputable def lamsCheck (N : Names) (S : CSig) (Te : Types) (g : List (Id × Kind) → Expr → Kind) (K : EncCfg)
    (P : Program) (gt : List Instance) (Le : List LambdaEntry) (L : List LambdaEntry)
    (C : List (LambdaEntry × LamCert)) : Bool :=
  L.all fun e => match e with
    | .LambdaEntry ps b ctx => C.any fun p => match p.1 with
      | .LambdaEntry qs d dctx => decide (qs = ps) && decide (d = b) && decide (dctx = ctx) &&
          lamCheck N S Te g K P gt Le ps b ctx p.2

theorem mem_lambda_mem {ps : List Param} {b : Expr} {ctx : List Param} :
    ∀ {L : List LambdaEntry}, mem_lambda ps b ctx L = true → LambdaEntry.LambdaEntry ps b ctx ∈ L
  | [], h => by simp [mem_lambda] at h
  | .LambdaEntry qs c d :: rest, h => by
    simp only [mem_lambda, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_lambda_mem h)

theorem lookup_mem_of_eq {x : Id} {k : Kind} : ∀ {Γ : List (Id × Kind)}, Γ.lookup x = some k → (x, k) ∈ Γ
  | [], h => by simp at h
  | (y, k') :: Γ, h => by
    by_cases hxy : x = y
    · subst hxy; simp only [List.lookup_cons_self, Option.some.injEq] at h; subst h; exact List.mem_cons_self
    · have : (x == y) = false := by simpa using hxy
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem_of_eq h)

/-- The check gives the encodings of the closures without type bindings of the lambdas of `L`,
whose encoded entries are in `Le`, given the relation of the empty type bindings. -/
theorem lamsCheck_sound {O : Oracle} {N : Names} {S : CSig} {Te : Types} {T0 : Nat → Ty}
    {g : List (Id × Kind) → Expr → Kind} {K : EncCfg} {P : Program} {gt : List Instance}
    {Le L : List LambdaEntry} {C : List (LambdaEntry × LamCert)}
    (h : lamsCheck N S Te g K P gt Le L C = true) (hTy : TysAt O N (TeOf Te) T0 [] [])
    (ps : List Param) (b : Expr) :
    LamEnc O N S.sig T0 K P gt L (QLe N Le) ps b [] := by
  intro ctx ts u hm hpts hty
  have hmem := mem_lambda_mem hm
  simp only [lamsCheck, List.all_eq_true] at h
  have he := h _ hmem
  simp only [List.any_eq_true] at he
  obtain ⟨⟨e, c⟩, -, hc⟩ := he
  obtain ⟨qs, d, dctx⟩ := e
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hc⟩ := hc
  have hsub : env_subst O [] = [] := rfl
  rw [hsub, entryCtx_nil] at hty
  rw [hsub] at hpts
  simp only [lamCheck, hty, Bool.and_eq_true, Bool.not_eq_true'] at hc
  obtain ⟨⟨⟨henc, hctx⟩, hcmp⟩, hle⟩ := hc
  have hk : kindOf K (.FunctionType (erase_all (subst_types [] (param_types qs))) (erase u)) =
      kindOf K (.FunctionType ts u) := by
    rw [hpts]; simp only [kindOf, kindsOf_erase, kindOf_erase]
  rw [hk] at henc
  refine ⟨TeOf Te, c.cl, c.u, fun x => c.ctx.lookup x, c.ps', c.body', [], encodesCheck_sound henc,
    hTy, fun h => ?_, fun x kx hx _ => ?_, rfl, hle⟩
  · rw [← kindsOf_erase K ts, ← hpts, kindsOf_erase] at h
    rw [kindsOf_erase] at hcmp
    rw [hcmp] at h; cases h
  · have hm' := List.all_eq_true.1 hctx _ (lookup_mem_of_eq hx)
    rw [entryCtx_nil]
    split at hm'
    · rename_i t ht; exact ⟨t, ht, kindEq_eq hm'⟩
    · cases hm'

end Inox.Encoded
