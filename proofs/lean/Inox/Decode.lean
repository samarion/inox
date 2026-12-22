import Inox.EncodedBack

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section Inj
variable {N : Names} {S : Sig} {Te : Nat → Ty → Prop} {Γ : Id → Option Kind}

theorem tuple_hd {a a' : Expr} {as as' : List Expr} {u : Bool}
    (h : ∃ cl k, Encodes N S Te cl Γ (.Tuple (a :: as)) (.Tuple (a' :: as')) k u) :
    ∃ cl k, Encodes N S Te cl Γ a a' k u := by
  obtain ⟨cl, k, h⟩ := h
  cases h with
  | tupleCons h1 _ => exact ⟨_, _, h1⟩
  | primOp hp _ _ => cases hp

theorem tuple_tl {a a' : Expr} {as as' : List Expr} {u : Bool}
    (h : ∃ cl k, Encodes N S Te cl Γ (.Tuple (a :: as)) (.Tuple (a' :: as')) k u) :
    ∃ cl k, Encodes N S Te cl Γ (.Tuple as) (.Tuple as') k u := by
  obtain ⟨cl, k, h⟩ := h
  cases h with
  | tupleCons _ h2 => exact ⟨_, _, h2⟩
  | primOp hp _ _ => cases hp

theorem tuple_hd' {a a' : Expr} {as as' : List Expr} {u cl : Bool} {k : Kind}
    (h : Encodes N S Te cl Γ (.Tuple (a :: as)) (.Tuple (a' :: as')) k u) :
    ∃ cl k, Encodes N S Te cl Γ a a' k u := tuple_hd ⟨_, _, h⟩

theorem tuple_tl' {a a' : Expr} {as as' : List Expr} {u cl : Bool} {k : Kind}
    (h : Encodes N S Te cl Γ (.Tuple (a :: as)) (.Tuple (a' :: as')) k u) :
    ∃ cl k, Encodes N S Te cl Γ (.Tuple as) (.Tuple as') k u := tuple_tl ⟨_, _, h⟩

set_option maxHeartbeats 0 in
/-- A flat encoding of the image of an operator on primitive values encodes its operands. -/
theorem prim_inv {e e' : Expr} {es es' : List Expr} {ks : List Inox.Prim.PrimK} {k : Inox.Prim.PrimK}
    (hp : Inox.Prim.PrimOp e e' es es' ks k) {Γ2 : Id → Option Kind} {e2 : Expr} {k2 : Kind}
    {u2 : Bool} {cl : Bool} (h2 : Encodes N S Te cl Γ2 e2 e' k2 u2) (_hu2 : u2 = true) :
    ∃ es2, (∃ cl k, Encodes N S Te cl Γ2 (.Tuple es2) (.Tuple es') k u2) ∧ (es = es2 → e = e2) := by
  cases hp <;> cases h2 <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)) <;>
    first
      | exact ⟨_, ⟨cl, _, ‹_›⟩, fun h => by cases h; rfl⟩
      | exact ⟨_, ⟨cl, _, by apply_rules [Encodes.tupleCons, Encodes.tupleNil]⟩, fun h => by cases h; rfl⟩

theorem encTy_inj {N : Names} {t t' : Ty} (h : noBag N t = true) (h' : noBag N t' = true)
    (e : encTy N t = encTy N t') : t = t' := by
  rw [← dec_enc N t h, e, dec_enc N t' h']

mutual
theorem encTys_self {N : Names} : ∀ {ts : List Ty}, (∀ t ∈ ts, encTy N t = t) → encTys N ts = ts
  | [], _ => by simp only [encTys]
  | t :: ts, h => by
    simp only [encTys, h t List.mem_cons_self,
      encTys_self fun u hu => h u (List.mem_cons_of_mem _ hu)]
theorem noBags_of {N : Names} : ∀ {ts : List Ty}, (∀ t ∈ ts, noBag N t = true) → noBags N ts = true
  | [], _ => by simp only [noBags]
  | t :: ts, h => by
    simp only [noBags, h t List.mem_cons_self,
      noBags_of fun u hu => h u (List.mem_cons_of_mem _ hu), Bool.and_self]
end

theorem enc_baseTy {N : Names} {t : Ty}
    (h : noBag N (baseTy t) = true ∧ encTy N (baseTy t) = baseTy t) :
    noBag N t = true ∧ encTy N t = t := by
  cases t <;> first | exact h | (simp only [baseTy] at h; simp only [noBag, encTy, h, and_self])

theorem enc_params {N : Names} : ∀ {ps : List Param}, (∀ p ∈ ps, noBag N (paramTy p) = true ∧
    encTy N (paramTy p) = paramTy p) → noBagPs N ps = true ∧ encParams N ps = ps
  | [], _ => by simp only [noBagPs, encParams, and_self]
  | .Param x t :: ps, h => by
    have h1 := h _ List.mem_cons_self
    have h2 := enc_params fun p hp => h p (List.mem_cons_of_mem _ hp)
    simp only [paramTy] at h1
    simp only [noBagPs, encParams, h1, h2, Bool.and_self, and_self]

/-- The encoder keeps the types without bags. -/
theorem pure_enc {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop} (hw : D N.wbag = none)
    {B : List Id} {t : Ty} (h : PureTy D ok R B t) : noBag N t = true ∧ encTy N t = t := by
  induction h with
  | int | bool | tparam _ => simp [noBag, encTy]
  | prim h => cases h <;> simp [noBag, encTy]
  | tuple _ ih =>
    simp only [noBag, encTy, noBags_of fun t h => (ih t h).1, encTys_self fun t h => (ih t h).2,
      and_self]
  | set _ _ ih => simp only [noBag, encTy, ih, and_self]
  | @adt s args tps ctors hs _ _ _ ih =>
    have hne : s ≠ N.wbag := fun e => by rw [e, hw] at hs; cases hs
    simp only [noBag, encTy, noBags_of fun t h => (ih t h).1, encTys_self fun t h => (ih t h).2,
      Bool.and_true, bne_iff_ne, ne_eq, hne, not_false_eq_true, and_self]
  | refine _ _ _ ih => simp only [noBag, encTy, ih, and_self]
  | sigma _ _ _ ihps ihu =>
    simp only [noBag, encTy, enc_params fun p hp => enc_baseTy (ihps p hp), enc_baseTy ihu,
      Bool.and_self, and_self]
  | map _ _ _ _ ih1 ih2 => simp only [noBag, encTy, ih1, ih2, Bool.and_self, and_self]

/-- No predicate refines a type of parameters on values that hold bags. -/
def _root_.Inox.Encoded.Sig.Unrefined (S : Sig) : Prop := ∀ Te k x p p', ¬ S.refine Te k x p p'

/-- The encoder makes of the type of a parameter of a quantifier what it makes of types. -/
theorem paramKind_enc (hw : S.sorts N.wbag = none) (hr : S.Unrefined) {t t' : Ty} {k : Kind}
    (h : ParamKind S N Te t t' k) : noBag N t = true ∧ encTy N t = t' := by
  induction h with
  | elem _ _ _ hT hn => exact ⟨hn, hT.symm⟩
  | pure h => exact pure_enc hw h
  | bag _ _ _ _ _ ih | set _ _ _ _ _ ih => simp only [noBag, encTy, ih, and_self]
  | map _ _ _ _ _ _ _ _ _ ih1 ih2 => simp only [noBag, encTy, ih1, ih2, Bool.and_self, and_self]
  | tupleNil => simp only [noBag, noBags, encTy, encTys, and_self]
  | tupleCons _ _ ih1 ih2 =>
    simp only [noBag, encTy, Ty.TupleType.injEq] at ih2
    simp only [noBag, noBags, encTy, encTys, ih1, ih2, Bool.and_self, and_self]
  | refine _ hp => exact absurd hp (hr _ _ _ _ _)

/-- The type of a parameter of a quantifier is determined by what the encoder makes of it, where
the wrapper of bags is no sort of the input. -/
theorem paramKind_inj (hw : S.sorts N.wbag = none) (hr : S.Unrefined) {t t' : Ty} {k : Kind}
    (h : ParamKind S N Te t t' k) {t2 : Ty} {k2 : Kind} (h2 : ParamKind S N Te t2 t' k2) : t = t2 :=
  let ⟨n1, e1⟩ := paramKind_enc hw hr h
  let ⟨n2, e2⟩ := paramKind_enc hw hr h2
  encTy_inj n1 n2 (e1.trans e2.symm)

/-- The parameters of a quantifier are determined by what the encoder makes of them. -/
theorem paramsOk_inj (hw : S.sorts N.wbag = none) (hr : S.Unrefined) {ps ps' : List Param} {ks : List Kind}
    (h : ParamsOk S N Te true ps ps' ks) :
    ∀ {ps2 : List Param} {ks2 : List Kind}, ParamsOk S N Te true ps2 ps' ks2 → ps = ps2 := by
  induction h with
  | nil => intro _ _ h2; cases h2; rfl
  | cons hk _ ih =>
    intro _ _ h2
    cases h2 with
    | cons hk' hr' => rw [paramKind_inj hw hr hk hk', ih hr']
    | oneWay hb => cases hb
  | oneWay hb => cases hb

/-- The encoder keeps parameters whose encoded types have values in any program. -/
theorem paramsOk_inhab {ps ps' : List Param} {ks : List Kind} (h : ParamsOk S N Te true ps ps' ks) :
    (∀ p ∈ ps', Inhab S Te (paramTy p)) → ps = ps' := by
  induction h with
  | nil => intro _; rfl
  | oneWay hb => cases hb
  | cons hk _ ih =>
    intro hi
    rw [ih fun p hp => hi p (by simp [hp])]
    have h1 := hi _ (List.mem_cons_self ..)
    simp only [paramTy] at h1
    have key : ∀ {t t' : Ty} {k : Kind}, ParamKind S N Te t t' k → Inhab S Te t' → t = t' := by
      intro t t' k hk h1
      cases hk with
      | elem _ _ _ hT _ =>
        cases h1 <;> cases t <;>
          first | rfl | (simp only [encTy, reduceCtorEq] at hT; done) | simpa only [encTy] using hT.symm
      | _ => cases h1 <;> rfl
    rw [key hk h1]

/-- The hypothesis of the induction in `encodes_inj`, for a part of the term. -/
theorem use_ih {a a' a2 : Expr} {u u2 : Bool} {Γ2 : Id → Option Kind}
    (ih : u = true → ∀ (Γ2 : Id → Option Kind) (e2 e'' : Expr) (u2 : Bool),
      (∃ cl2 k2, Encodes N S Te cl2 Γ2 e2 e'' k2 u2) → e'' = a' → u2 = true → a = e2)
    (hu : u = true) (hu2 : u2 = true) (h : ∃ cl2 k2, Encodes N S Te cl2 Γ2 a2 a' k2 u2) :
    a = a2 := ih hu _ _ _ _ h rfl hu2

set_option maxHeartbeats 0 in
/-- A flat encoding determines the term it encodes: two flat encodings with the same encoded
term encode the same input term, whatever their environments and kinds. The
wrapper of bags is no sort of the input. -/
theorem encodes_inj (hw : S.sorts N.wbag = none) (hr : S.Unrefined) :
    ∀ {cl : Bool} {Γ : Id → Option Kind} {e1 e' : Expr} {k1 : Kind} {u1 : Bool},
      Encodes N S Te cl Γ e1 e' k1 u1 → u1 = true →
      ∀ (Γ2 : Id → Option Kind) (e2 e'' : Expr) (u2 : Bool), (∃ cl2 k2, Encodes N S Te cl2 Γ2 e2 e'' k2 u2) → e'' = e' →
        u2 = true → e1 = e2 := by
  intro cl Γ e1 e' k1 u1 h1
  induction h1
  case uninterp hf _ hnb _ _ _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    cases h2 <;> (try (cases hE; done))
    case uninterp =>
      simp only [Expr.UninterpretedCall.injEq] at hE
      obtain ⟨rfl, ht, rfl⟩ := hE
      rw [encTys_inj hnb ‹noBags N _ = true› ht.symm,
        Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, _, ‹_›⟩ rfl hu2)]
    subst hE; cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›
  case callPoly hf _ hnb _ _ _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    cases h2 <;> (try (cases hE; done)) <;> (try (cases hu2; done))
    case callPoly =>
      simp only [Expr.FunctionInvocation.injEq] at hE
      obtain ⟨rfl, ht, rfl⟩ := hE
      rw [encTys_inj hnb ‹noBags N _ = true› ht.symm,
        Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, _, ‹_›⟩ rfl hu2)]
    subst hE; cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›
  case primOp =>
    rename_i ih
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    subst hE
    obtain ⟨es2, hT, hre⟩ := prim_inv ‹Inox.Prim.PrimOp _ _ _ _ _ _› h2 hu2
    exact hre (Expr.Tuple.inj (ih hu _ _ _ _ hT rfl hu2))
  case adt tps tps' es es' hc htps hnb _ _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases hu2; done)) <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)) <;>
      (have ha2 := ‹Encodes _ _ _ _ _ _ (.Tuple es') _ _›
       rw [encTys_inj hnb ‹noBags N _ = true› (htps.symm.trans ‹_ = encTys N _›),
         Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, _, ha2⟩ rfl hu2)])
  case adtApp tps tps' es es' hc _ htps hnb _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases hu2; done)) <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)) <;>
      (have ha2 := ‹Encodes _ _ _ _ _ _ (.Tuple es') _ _›
       rw [encTys_inj hnb ‹noBags N _ = true› (htps.symm.trans ‹_ = encTys N _›),
         Expr.Tuple.inj (ih hu _ _ _ _ ⟨_, _, ha2⟩ rfl hu2)])
  case setEmpty t ht =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    cases h2 <;> (try (cases hE; done))
    case setEmpty ht2 =>
      simp only [Expr.FiniteSet.injEq, true_and] at hE
      rw [encTy_inj ht ht2 hE.symm]
    subst hE; cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›
  case mapEmpty hkt hvt _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    cases h2 <;> (try (cases hE; done))
    case mapEmpty hkt2 hvt2 hd2 =>
      simp only [Expr.FiniteMap.injEq, true_and] at hE
      obtain ⟨rfl, ek, ev⟩ := hE
      rw [encTy_inj hkt hkt2 ek.symm, encTy_inj hvt hvt2 ev.symm,
        ih hu _ _ _ _ ⟨_, _, hd2⟩ rfl hu2]
    subst hE; cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›
  case lambda hub _ Γ0 ps ps' body body' ks k _ _ _ hp _ hps hnb _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    case lambda =>
      have hub2 := ‹S.flatFns = true ∨ u2 = true → _›
      have hb2 := ‹Encodes _ _ _ _ _ _ body' _ _›
      rw [encParams_inj hnb ‹noBagPs N _ = true› (hps.symm.trans ‹_ = encParams N _›),
        ih (hub (.inr hu)) _ _ _ _ ⟨_, _, hb2⟩ rfl (hub2 (.inr hu2))]
  case forall_ hub _ _ _ _ _ _ _ _ htw hk _ _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    obtain rfl := htw (.inl hu)
    subst hE
    cases h2 <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    all_goals have hub2 := ‹u2 = true → _› hu2
    case forall_ =>
      have hk2 := ‹ParamsOk S N Te _ _ _ _›
      obtain rfl := ‹u2 = true ∨ _ → _› (.inl hu2)
      rw [paramsOk_inj hw hr hk hk2, ih (hub hu) _ _ _ _ ⟨_, _, ‹_›⟩ rfl hub2]
    case forallUnused =>
      rw [paramsOk_inhab hk ‹∀ p ∈ _, Inhab _ _ (paramTy p)›,
        ih (hub hu) _ _ _ _ ⟨_, _, ‹_›⟩ rfl hub2]
  case forallUnused hub _ _ _ _ _ hps _ _ ih =>
    intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
    subst hE
    cases h2 <;> (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›))
    all_goals have hub2 := ‹u2 = true → _› hu2
    case forall_ =>
      have hk2 := ‹ParamsOk S N Te _ _ _ _›
      obtain rfl := ‹u2 = true ∨ _ → _› (.inl hu2)
      rw [paramsOk_inhab hk2 hps, ih (hub hu) _ _ _ _ ⟨_, _, ‹_›⟩ rfl hub2]
    case forallUnused => rw [ih (hub hu) _ _ _ _ ⟨_, _, ‹_›⟩ rfl hub2]
  all_goals intro hu Γ2 e2 e'' u2 ⟨_, k2, h2⟩ hE hu2
  all_goals (try (cases hu; done))
  all_goals (subst hE; cases h2 <;>
    (try (cases ‹Inox.Prim.PrimOp _ _ _ _ _ _›)) <;>
    (try rfl) <;>
    (congr 1 <;> (try congr 1) <;>
      first
        | exact use_ih ‹_› hu hu2 ⟨_, _, ‹_›⟩
        | exact use_ih ‹_› hu hu2 (tuple_hd' ‹_›)
        | exact use_ih ‹_› hu hu2 (tuple_hd (tuple_tl' ‹_›))
        | exact Expr.Tuple.inj (use_ih ‹_› hu hu2 ⟨_, _, ‹_›⟩)
        | exact Expr.And.inj (use_ih ‹_› hu hu2 ⟨_, _, ‹_›⟩)
        | exact Expr.Or.inj (use_ih ‹_› hu hu2 ⟨_, _, ‹_›⟩)
        | exact Expr.PropAnd.inj (use_ih ‹_› hu hu2 ⟨_, _, ‹_›⟩)
        | exact Expr.PropOr.inj (use_ih ‹_› hu hu2 ⟨_, _, ‹_›⟩)))

end Inj

end Inox.Encoded
