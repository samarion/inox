import Inox.EncodedWith

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section Inj
variable {N : Names} {S : Sig} {Te : Ty} {Γ : Id → Option Kind}

theorem tuple_hd {a a' : Expr} {as as' : List Expr} {u : Bool}
    (h : ∃ k, Encodes N S Te Γ (.Tuple (a :: as)) (.Tuple (a' :: as')) k u) :
    ∃ k, Encodes N S Te Γ a a' k u := by
  obtain ⟨k, h⟩ := h
  cases h with
  | tupleCons h1 _ => exact ⟨_, h1⟩
  | primOp hp _ _ => cases hp

theorem tuple_tl {a a' : Expr} {as as' : List Expr} {u : Bool}
    (h : ∃ k, Encodes N S Te Γ (.Tuple (a :: as)) (.Tuple (a' :: as')) k u) :
    ∃ k, Encodes N S Te Γ (.Tuple as) (.Tuple as') k u := by
  obtain ⟨k, h⟩ := h
  cases h with
  | tupleCons _ h2 => exact ⟨_, h2⟩
  | primOp hp _ _ => cases hp

theorem tuple_hd' {a a' : Expr} {as as' : List Expr} {u : Bool} {k : Kind}
    (h : Encodes N S Te Γ (.Tuple (a :: as)) (.Tuple (a' :: as')) k u) :
    ∃ k, Encodes N S Te Γ a a' k u := tuple_hd ⟨_, h⟩

theorem tuple_tl' {a a' : Expr} {as as' : List Expr} {u : Bool} {k : Kind}
    (h : Encodes N S Te Γ (.Tuple (a :: as)) (.Tuple (a' :: as')) k u) :
    ∃ k, Encodes N S Te Γ (.Tuple as) (.Tuple as') k u := tuple_tl ⟨_, h⟩

set_option maxHeartbeats 0 in
/-- A flat encoding of the image of an operator on primitive values encodes its operands. -/
theorem prim_inv {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK} {k : Inox.Prim.PrimK}
    (hp : Inox.Prim.PrimOp e e' es es' ks k) {Γ2 : Id → Option Kind} {e2 : Expr} {k2 : Kind}
    {u2 : Bool} (h2 : Encodes N S Te Γ2 e2 e' k2 u2) (_hu2 : u2 = true) :
    ∃ es2, (∃ k, Encodes N S Te Γ2 (.Tuple es2) (.Tuple es') k u2) ∧ (es = es2 → e = e2) := by
  cases hp <;> cases h2 <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)) <;>
    first
      | exact ⟨_, ⟨_, ‹_›⟩, fun h => by cases h; rfl⟩
      | exact ⟨_, ⟨_, by apply_rules [Encodes.tupleCons, Encodes.tupleNil]⟩, fun h => by cases h; rfl⟩

/-- Types made of the element type decode to themselves when it does. -/
theorem decTys_const {N : Names} {Te : Ty} (hTe : decTy N Te = Te) :
    ∀ {tps : List Ty}, (∀ t ∈ tps, t = Te) → decTys N tps = tps
  | [], _ => rfl
  | t :: ts, h => by
    simp only [decTys]
    rw [h t (by simp), hTe, ← h t (by simp), decTys_const hTe (fun x hx => h x (by simp [hx]))]

/-- The type arguments of a monomorphic constructor are those it is encoded from. -/
theorem adt_tps {N : Names} {Te : Ty} (hTe : decTy N Te = Te) {tps tps2 : List Ty}
    (h : ∀ t ∈ tps, t = Te) (he : tps = encTys N tps2) (hnb : noBags N tps2 = true) :
    tps = tps2 := by
  rw [← decs_encs N tps2 hnb, ← he, decTys_const hTe h]

/-- The type of a parameter of a quantifier is determined by what the encoder makes of it, where
the wrapper of bags is no sort of the input. -/
theorem paramKind_inj (hw : S.sorts N.wbag = none) {t t' : Ty} {k : Kind}
    (h : ParamKind S N Te t t' k) :
    ∀ {t2 : Ty} {k2 : Kind}, ParamKind S N Te t2 t' k2 → t = t2 := by
  have hb : ∀ {A : List Ty}, ¬ PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) []
      (.ADTType N.wbag A) := by
    intro A hp
    cases hp with
    | prim h => cases h
    | adt hs _ _ _ => rw [hw] at hs; cases hs
  have ht : ∀ {t t' : Ty} {k : Kind}, ParamKind S N Te t t' k →
      PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] t' → t = t' := by
    intro t t' k h
    induction h with
    | elem _ | pure _ | tupleNil => intro _; rfl
    | bag _ => intro hp; exact absurd hp hb
    | tupleCons _ _ ih1 ih2 =>
      intro hp
      cases hp with
      | prim h => cases h
      | tuple hts =>
        rw [ih1 (hts _ (by simp)), Ty.TupleType.inj (ih2 (.tuple fun x hx => hts x (by simp [hx])))]
  induction h with
  | elem _ => intro t2 k2 h2; cases h2 <;> rfl
  | pure h => intro t2 k2 h2; exact (ht h2 h).symm
  | bag _ =>
    intro t2 k2 h2
    cases h2 with
    | pure h => exact absurd h hb
    | bag _ => rfl
  | tupleNil => intro t2 k2 h2; cases h2 <;> rfl
  | tupleCons h hr ih1 ih2 =>
    intro t2 k2 h2
    cases h2 with
    | pure hp => exact ht (.tupleCons h hr) hp
    | tupleCons h' hr' => rw [ih1 h', Ty.TupleType.inj (ih2 hr')]

/-- The parameters of a quantifier are determined by what the encoder makes of them. -/
theorem paramsOk_inj (hw : S.sorts N.wbag = none) {ps ps' : List Param} {ks : List Kind}
    (h : ParamsOk S N Te ps ps' ks) :
    ∀ {ps2 : List Param} {ks2 : List Kind}, ParamsOk S N Te ps2 ps' ks2 → ps = ps2 := by
  induction h with
  | nil => intro _ _ h2; cases h2; rfl
  | cons hk _ ih =>
    intro _ _ h2
    cases h2 with
    | cons hk' hr' => rw [paramKind_inj hw hk hk', ih hr']

/-- The encoder keeps parameters whose encoded types have values in any program. -/
theorem paramsOk_inhab {ps ps' : List Param} {ks : List Kind} (h : ParamsOk S N Te ps ps' ks) :
    (∀ p ∈ ps', Inhab Te (paramTy p)) → ps = ps' := by
  induction h with
  | nil => intro _; rfl
  | cons hk _ ih =>
    intro hi
    rw [ih fun p hp => hi p (by simp [hp])]
    have h1 := hi _ (List.mem_cons_self ..)
    simp only [paramTy] at h1
    cases h1 <;> cases hk <;> rfl

set_option maxHeartbeats 0 in
/-- A flat encoding determines the term it encodes: two flat encodings with the same encoded
term encode the same input term, whatever their environments and kinds. The
wrapper of bags is no sort of the input. -/
theorem encodes_inj (hTe : decTy N Te = Te) (hw : S.sorts N.wbag = none) :
    ∀ {Γ : Id → Option Kind} {e1 e' : Expr} {k1 : Kind} {u1 : Bool},
      Encodes N S Te Γ e1 e' k1 u1 → u1 = true →
      ∀ (Γ2 : Id → Option Kind) (e2 e'' : Expr) (u2 : Bool), (∃ k2, Encodes N S Te Γ2 e2 e'' k2 u2) → e'' = e' →
        u2 = true → e1 = e2 := by
  intro Γ e1 e' k1 u1 h1
  induction h1
  case uninterp =>
    rename_i ih
    intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
    cases h2 <;> (try (cases hE; done))
    case uninterp =>
      simp only [Expr.UninterpretedCall.injEq] at hE
      obtain ⟨rfl, htp, rfl⟩ := hE
      have := Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, ‹_›⟩ rfl hu2)
      rw [htp, this]
    subst hE; cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›
  case primOp =>
    rename_i ih
    intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
    subst hE
    obtain ⟨es2, hT, hre⟩ := prim_inv ‹Inox.Prim.PrimOp _ _ _ _ _ _› h2 hu2
    exact hre (Expr.Tuple.inj (ih hu _ _ _ _ hT rfl hu2))
  case adt tps es es' hc htps _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases hu2; done)) <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    case adt ha2 =>
      rw [Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, ha2⟩ rfl hu2)]
    case adtApp =>
      have ha2 := ‹Encodes _ _ _ _ _ (.Tuple es') _ _›
      rw [adt_tps hTe htps ‹_ = encTys N _› ‹noBags N _ = true›, Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, ha2⟩ rfl hu2)]
  case adtApp tps tps' es es' hc _ htps hnb ih =>
    intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases hu2; done)) <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    case adt htps2 ha2 =>
      rw [(adt_tps hTe htps2 htps hnb).symm, Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, ha2⟩ rfl hu2)]
    case adtApp =>
      have ha2 := ‹Encodes _ _ _ _ _ (.Tuple es') _ _›
      rw [encTys_inj hnb ‹noBags N _ = true› (htps.symm.trans ‹_ = encTys N _›), Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, ha2⟩ rfl hu2)]
  case callMono tps es es' hf hu0 _ htps ih =>
    intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases hu2; done)) <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    case callMono =>
      have ha2 := ‹Encodes _ _ _ _ _ (.Tuple es') _ _›
      subst_vars
      rw [ Expr.Tuple.inj (ih rfl _ _ _ _ ⟨_, ha2⟩ rfl rfl)]
  case lambda hub Γ0 ps ps' body body' ks k _ _ _ hp _ hps hnb ih =>
    intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    case lambda =>
      have hub2 := ‹S.flatFns = true ∨ u2 = true → _›
      have hb2 := ‹Encodes _ _ _ _ _ body' _ _›
      rw [encParams_inj hnb ‹noBagPs N _ = true› (hps.symm.trans ‹_ = encParams N _›),
        ih (hub (.inr hu)) _ _ _ _ ⟨_, hb2⟩ rfl (hub2 (.inr hu2))]
  case forall_ hub _ _ _ _ _ _ hk _ _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    all_goals have hub2 := ‹u2 = true → _› hu2
    case forall_ =>
      have hk2 := ‹ParamsOk _ _ _ _ _ _›
      rw [paramsOk_inj hw hk hk2, ih (hub hu) _ _ _ _ ⟨_, ‹_›⟩ rfl hub2]
    case forallUnused =>
      rw [paramsOk_inhab hk ‹∀ p ∈ _, Inhab _ (paramTy p)›, ih (hub hu) _ _ _ _ ⟨_, ‹_›⟩ rfl hub2]
  case forallUnused hub _ _ _ _ hps _ _ _ _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    all_goals have hub2 := ‹u2 = true → _› hu2
    case forall_ =>
      have hk2 := ‹ParamsOk S N Te _ _ _›
      rw [paramsOk_inhab hk2 hps, ih (hub hu) _ _ _ _ ⟨_, ‹_›⟩ rfl hub2]
    case forallUnused => rw [ih (hub hu) _ _ _ _ ⟨_, ‹_›⟩ rfl hub2]
  all_goals intro hu Γ2 e2 e'' u2 ⟨k2, h2⟩ hE hu2
  all_goals (try (cases hu; done))
  all_goals (subst hE; cases h2 <;> (try (cases hu2; done)) <;>
    (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)) <;>
    (try rfl) <;>
    (congr 1 <;> (try congr 1) <;>
      solve_by_elim (maxDepth := 8) [tuple_hd', tuple_tl', tuple_hd, tuple_tl, rfl, Exists.intro, Expr.And.inj, Expr.Or.inj, Expr.Tuple.inj, Expr.PropAnd.inj, Expr.PropOr.inj]))

end Inj

end Inox.Encoded
