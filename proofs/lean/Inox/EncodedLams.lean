/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.FnApplyBack
public import Inox.FnAdmit
public import Inox.LambdaBack
public import Inox.Joined.FnArgs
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
# The encoded program admits the closures of its lambdas

The proofs of certificates build closures of the lambdas of the input that they read
(`Oracle.AdmitsLams`), of integer and Boolean parameters and results. The oracle of an encoded
program admits those (`encOracle_closure`): such a closure relates to a closure of the input
(`lambda_back`), which is of the same type (`fn_typed_back`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Joined

variable {O : Oracle} {Ps P : Program} {N : Inox.Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig}

theorem detC_of (hT : O.Answered) {q : Question} {β : Bool} (h : O.Det q β) :
    O.DetC QEquiv.SQ q β := h.detC QEquiv.sq_equivalence hT.rhs_sq

/-- The kind of a type of integers or Booleans. -/
def ibKind : Ty → Kind
  | .BooleanType => .bool
  | _ => .int

theorem enc_ib {T : Ty} (h : intOrBool T = true) : encTy N T = T := by
  cases T <;> simp [intOrBool] at h <;> rfl

theorem encs_ib : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → encTys N Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [encTys, enc_ib (h T (.head _)), encs_ib fun T hT => h T (.tail _ hT)]

private theorem erase_ib {U : Ty} (hU : intOrBool U = true) : erase U = U := by
  revert hU; cases U <;> simp [intOrBool, erase]

private theorem erase_all_ib : ∀ {Ts : List Ty}, (∀ T ∈ Ts, intOrBool T = true) → erase_all Ts = Ts
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [erase_all, erase_ib (h T (.head _)), erase_all_ib fun T hT => h T (.tail _ hT)]

/-- A value of a type of integers or Booleans relates to itself. -/
theorem rel_ib (hO : O.Sound) (hT : O.Answered) {Q : Program} {env : Env} {T : Ty} {v : Value}
    (h : intOrBool T = true) (hv : O.has_type Q env v T = true) :
    Rel O P N R E T0 S (ibKind T) v v := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
  cases T <;> simp [intOrBool] at h <;> cases v <;> simp at hv
  · exact .int _
  · exact .bool _

theorem rel_ibs (hO : O.Sound) (hT : O.Answered) {Q : Program} {env : Env} :
    ∀ {Ts : List Ty} {vs : List Value}, (∀ T ∈ Ts, intOrBool T = true) →
      O.have_types Q env vs Ts = true →
        Rel O P N R E T0 S (.tuple (Ts.map ibKind)) (.TupleV vs) (.TupleV vs)
  | [], vs, _, hv => by
    rw [(hT.so hO).have_types _ _ _ _ (hT.wf (q := .have_types ..) hv)] at hv
    cases vs with
    | nil => exact .tupleNil
    | cons => simp at hv
  | T :: Ts, vs, h, hv => by
    have hw := hT.wf (q := .have_types ..) hv
    rw [(hT.so hO).have_types _ _ _ _ hw] at hv
    cases vs with
    | nil => simp at hv
    | cons v vs =>
      simp only [Bool.and_eq_true] at hv
      exact .tupleCons (rel_ib hO hT (h T (.head _)) hv.1)
        (rel_ibs hO hT (fun T hT => h T (.tail _ hT)) hv.2)

/-- Values of a kind of integers or Booleans relate to themselves only. -/
theorem relE_ib {T : Ty} {v v' : Value} (h : RelE O P N R E T0 S (ibKind T) v v') : v = v' := by
  obtain ⟨w, hr, he⟩ := h
  have : v = w ∧ ((∃ n, w = .IntV n) ∨ ∃ b, w = .BoolV b) := by
    unfold ibKind at hr
    split at hr <;> cases hr
    · exact ⟨rfl, .inr ⟨_, rfl⟩⟩
    · exact ⟨rfl, .inl ⟨_, rfl⟩⟩
  obtain ⟨rfl, ⟨n, rfl⟩ | ⟨b, rfl⟩⟩ := this <;>
  · have := (Inox.Equivalent.eqv_iff _ _).1 he
    cases v' <;> simp only [Inox.Equivalent.Inv] at this <;> simp_all

/-- A function of the input of integer and Boolean parameters and result is of the type of a function that
it relates to, where it is admitted. -/
theorem has_type_back (hO : O.Sound) (hT : O.Answered) (hR : O.Respects)
    (hs : FnTyping.SameFns Ps P)
    (ha : ∀ ks k f f', Rel O P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyBack O Ps P
        (fun vs vs' => Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel O P N R E T0 S k) f f')
    {ts : List Ty} {u : Ty} (hts : ∀ T ∈ ts, intOrBool T = true) (hu : intOrBool u = true)
    {f f' : Value} (hr : RelE O P N R E T0 S (.fn (ts.map ibKind) (ibKind u)) f f')
    (hp : FnTyping.ParamsAre O (.Env [] []) ts f)
    (hadm : admitted O Ps (.FunctionType ts u) f = true)
    (h1 : O.function_has_type P (.Env [] []) f' ts u = true)
    (h2 : O.function_terminates P (.Env [] []) f' ts = true) :
    O.has_type Ps (.Env [] []) f (.FunctionType ts u) = true := by
  have args : FnTyping.FwdAlike O Ps P
      (fun vs vs' => RelE O P N R E T0 S (.tuple (ts.map ibKind)) (.TupleV vs) (.TupleV vs'))
      (.Env [] []) (.Env [] []) ts ts := by
    refine ⟨fun vs => ?_, fun vs hv => ⟨vs, ?_, (rel_ibs hO hT hts hv).toE⟩⟩
    · exact (det_have_types_ib_any vs hts).imp fun _ h => detC_of hT h
    · obtain ⟨β, d1, d2⟩ := det_have_types_ib_two (O := O) (P := Ps) (Q := P) (env := .Env [] [])
        (env' := .Env [] []) vs hts
      have e1 := hT.detC _ _ (detC_of hT d1)
      rw [show O.answer (.have_types Ps (.Env [] []) vs ts) = true from hv] at e1
      exact (hT.detC _ _ (detC_of hT d2)).trans e1.symm
  have res : FnTyping.PairBack O Ps P (RelE O P N R E T0 S (ibKind u)) (.Env [] []) (.Env [] []) u u := by
    intro v v' h hv
    obtain rfl := relE_ib h
    obtain ⟨β, d1, d2⟩ := det_has_type_ib_two (O := O) (P := Ps) (Q := P) (env := .Env [] [])
      (env' := .Env [] []) hu v
    have e1 := hT.detC _ _ (detC_of hT d2)
    rw [show O.answer (.has_type P (.Env [] []) v u) = true from hv] at e1
    exact (hT.detC _ _ (detC_of hT d1)).trans e1.symm
  have e1 : erase_all (O.resolve_all [] ts) = ts := by
    rw [Inox.Bridge.resolve_all_empty hO, erase_all_ib hts]
  have e2 : erase (O.resolve [] u) = u := by rw [Inox.Bridge.resolve_empty hO, erase_ib hu]
  have hb := applyBack_ev hT hR ha hr
  have hcg : O.congruent Ps f = true := by
    cases f with
    | ClosureV ps b e =>
      refine hT.detC _ _ (congruent_ib hO hT hts (hp.trans e1) fun qa hqa vs n r e hv => ?_)
      obtain ⟨vs', hv', hR⟩ := args.fwd vs hv
      obtain ⟨m, r', e', hR'⟩ := hb.hope _ _ hR n r (hqa.apply_hopeful e)
      obtain rfl := relE_ib hR'
      have ht := (fht_with hO hT h1 hT.hopeful_consistentC e').2 hv'
      rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) ht)] at ht
      cases u <;> simp [intOrBool] at hu <;> cases r <;> simp at ht
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    | _ => exact hp.elim
  refine FnTyping.fn_typed_back hO hT hs ⟨?_, ?_, args, res⟩ hb hp ?_ h1 h2 hcg
  · simpa only [env_types, env_vars, e1] using args
  · simpa only [env_types, env_vars, e2] using res
  · simpa only [env_types, Inox.Bridge.resolve_empty hO] using hadm

section
variable {G : List (Ty × Kind)} {L : List LambdaEntry}

open Classical in
/-- **The oracle of the encoded program admits the closures of an encoded lambda** of integer and
Boolean parameters and result that are of a type of `G` but for being admitted, where the values
that it captures relate to values of the input, of which `Q` holds, and the closures of the
lambda of the input at such values are admitted. -/
theorem encOracle_closure (hO : O.Sound) (hT : O.Answered) (hR : O.Respects) (hne : Ps ≠ P)
    (hs : FnTyping.SameFns Ps P)
    (ha : ∀ ks k f f', Rel (encOracle O Ps P N R E T0 S G L) P N R E T0 S (.fn ks k) f f' →
      FnTyping.ApplyBack (encOracle O Ps P N R E T0 S G L) Ps P
        (fun vs vs' => Rel (encOracle O Ps P N R E T0 S G L) P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs'))
        (Rel (encOracle O Ps P N R E T0 S G L) P N R E T0 S k) f f')
    {ts : List Ty} {u : Ty} (hts : ∀ T ∈ ts, intOrBool T = true) (hu : intOrBool u = true)
    (hm : (.FunctionType ts u, .fn (ts.map ibKind) (ibKind u)) ∈ G)
    {Te : Nat → Ty → Prop} {cl w : Bool} {Γ : Id → Option Kind} {ps ps' : List Param}
    {body body' : Expr}
    (he : Encodes N S Te cl Γ (.Lambda ps body) (.Lambda ps' body') (.fn (ts.map ibKind) (ibKind u)) w)
    (hTy : TysAt O N Te T0 [] []) (hps : param_types ps = ts)
    (hArg : S.cmpArgs (ts.map ibKind) = true →
      ArgTy S N (fun i T => T = T0 i) (.TupleType ts) (.tuple (ts.map ibKind)))
    {Q : Id → Value → Prop} {vars' : List Binding}
    (hcap : ∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
      ∃ v v', lookup_var vars' x = .Ok v' ∧ Q x v ∧ RelE O P N R E T0 S kx v v')
    (hadm : ∀ vars, (∀ x kx, Γ x = some kx → occurs_free x (.Lambda ps body) = true →
        ∃ v, lookup_var vars x = .Ok v ∧ Q x v) →
      admitted (encOracle O Ps P N R E T0 S G L) Ps (.FunctionType ts u) (.ClosureV ps body (.Env [] vars)) = true)
    (h1 : (encOracle O Ps P N R E T0 S G L).function_has_type P (.Env [] [])
      (.ClosureV ps' body' (.Env [] vars')) ts u = true)
    (h2 : (encOracle O Ps P N R E T0 S G L).function_terminates P (.Env [] [])
      (.ClosureV ps' body' (.Env [] vars')) ts = true)
    (hc : admissible (encOracle O Ps P N R E T0 S G L) P L (.FunctionType ts u)
      (.ClosureV ps' body' (.Env [] vars')) = true) :
    admitted (encOracle O Ps P N R E T0 S G L) P (.FunctionType ts u)
      (.ClosureV ps' body' (.Env [] vars')) = true := by
  have hO1 := encOracle_sound (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hT1 := encOracle_answered (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hR1 := encOracle_respects (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO hT hR hne
  have hrel := rel_oracle (encOracle_same (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0)
    (S := S) (G := G) (L := L) hO) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S)
  have hte : erase_all ts = ts := erase_all_ib hts
  have her : erase (.FunctionType ts u) = .FunctionType ts u := by simp only [erase, hte, erase_ib hu]
  have hr0 : O.resolve [] (.TupleType ts) = .TupleType ts := by
    have := Inox.Bridge.resolve_empty hO (.TupleType ts)
    exact this
  obtain ⟨vars, hq, hf⟩ := lambda_back he (tys := []) (tys' := []) (vars' := vars') hTy
    (by rw [hps, hr0]; simp only [erase, hte]; exact hArg) hcap
  have hf1 : RelE (encOracle O Ps P N R E T0 S G L) P N R E T0 S (.fn (ts.map ibKind) (ibKind u))
      (.ClosureV ps body (.Env [] vars)) (.ClosureV ps' body' (.Env [] vars')) := by
    obtain ⟨g, hg, e⟩ := hf
    exact ⟨g, hrel ▸ hg, e⟩
  have hty := has_type_back hO1 hT1 hR1 hs ha hts hu hf1
    (by simp only [FnTyping.ParamsAre, env_types, hps]) (hadm vars hq) h1 h2
  rw [encOracle_has_type] at hty
  unfold admitted
  simp only [encOracle_lambdas, hc, Bool.true_and, Bool.or_eq_true]
  right
  show encAdmits O Ps P N R E T0 S G P (erase (.FunctionType ts u)) _ = true
  have hen : encTy N (.FunctionType ts u) = .FunctionType ts u := by
    simp only [encTy, encs_ib hts, enc_ib hu]
  unfold encAdmits
  rw [ite_eq_left ⟨rfl, _, _, hm, by rw [her, hen]⟩]
  refine decide_eq_true_iff.mpr ?_
  exact ⟨_, _, _, hm, by rw [her, hen], hty, hf⟩
end

end Inox.Encoded
