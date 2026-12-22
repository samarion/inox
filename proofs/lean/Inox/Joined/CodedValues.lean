/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ParamGuards

/-!
# Function values inside data

A value is lowered to a value of the query that holds an integer in the place of each function
value in it, in the components of tuples and in the fields of data. The typing symbol of a type
that isn't itself one of functions reads such an integer as the code of a function value at any
type (`codesT`). `coded_csame` says that this is enough: values of a type `T` that are lowered to
one value are of one class at `T`, where the integers of one of them stand for its function values
at the types of their places (`Coded`).

The one alternative is that such an integer is the code of no function value of the type of its
place, and the function value there is the default one of that type (`DfltIn`). It is one of the
value whose integers are known, and not of the other one: the default function value of a type is
of no other type (`dfltV_ty`), so that an integer that stands for it as the default one at another
type isn't the code of a function value of the type of its place.

With it, an argument of any type with contracts at any depth, such as a tuple with function values
in it, at whose lowering the typing symbol of the type is `true`, is of the type
(`param_typed_coded`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Classes Inox.Encoded
open Inox.Simplified (OfTy OfTys)

set_option linter.unusedSectionVars false
variable {O : Oracle} {P : Program} {cd : Ty → Value → Int}

/-! ## The default function value of a type is of no other type -/

mutual
/-- The default expression of a type is of the type, where the types of type parameters are those of
the input. -/
theorem dfltE_tcS {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Id × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    (hσ : ∀ T : Ty, erase (esubst (fun y => σ.lookup y) T) = erase T) :
    ∀ {T : Ty} {e : Expr} {Γ : List (Id × Ty)}, dfltE T = some e →
      tcE cs ss GT σ Γ e = some (erase T)
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .UnitType, _, _, h | .RealType, _, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h; simp [tcE, erase]
  | .StringType, _, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h; simp [tcE, erase, value_in_range, valid_chars]
  | .SetType T, _, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h
    simp [tcE, tcL, erase, hσ T]
  | .BagType T, _, _, h => by
    simp only [dfltE, Option.some.injEq] at h; subst h
    simp [tcE, tcP, erase, hσ T]
  | .TupleType Ts, _, _, h => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨es, h, rfl⟩ := h
    simp [tcE, erase, dfltEs_tcS hσ h]
  | .FunctionType Ts U, _, _, h => by
    simp only [dfltE, Option.map_eq_some_iff] at h
    obtain ⟨b, h, rfl⟩ := h
    simp only [tcE, erase, dfltE_tcS hσ h, Option.map_some, param_types_dflt]
    rw [erases_esubst hσ Ts]
  | .CharType, _, _, h | .BVType _ _, _, _, h | .FPType _ _, _, _, h | .RoundingModeType, _, _, h
  | .TypeParameter _, _, _, h | .MapType _ _, _, _, h | .ADTType _ _, _, _, h
  | .RefinementType _ _ _, _, _, h | .PropType, _, _, h | .PiType _ _, _, _, h
  | .SigmaType _ _, _, _, h => by simp [dfltE] at h
theorem dfltEs_tcS {cs : List Constructor} {ss : List ADTSort}
    {GT : List (Id × List Ty × List Ty × Ty)} {σ : List (Id × Ty)}
    (hσ : ∀ T : Ty, erase (esubst (fun y => σ.lookup y) T) = erase T) :
    ∀ {Ts : List Ty} {es : List Expr} {Γ : List (Id × Ty)}, dfltEs Ts = some es →
      tcL cs ss GT σ Γ es = some (erase_all Ts)
  | [], _, _, h => by simp only [dfltEs, Option.some.injEq] at h; subst h; simp [tcL, erase_all]
  | T :: Ts, _, _, h => by
    simp only [dfltEs] at h
    split at h
    · next e es he hes =>
      cases h
      simp [tcL, erase_all, dfltE_tcS hσ he, dfltEs_tcS hσ hes]
    · cases h
theorem erases_esubst {σ : List (Id × Ty)}
    (hσ : ∀ T : Ty, erase (esubst (fun y => σ.lookup y) T) = erase T) : ∀ Ts : List Ty,
      erase_all (Ts.map (esubst fun y => σ.lookup y)) = erase_all Ts
  | [] => rfl
  | T :: Ts => by simp only [List.map_cons, erase_all, hσ T, erases_esubst hσ Ts]
end

/-- The default function value of a type is of the type only. -/
theorem dfltV_ty {T A : Ty} {v : Value} (h : dfltV T = some v) (hv : TCV O P A v)
    (hA : isArrow A = true) : A = erase T := by
  cases T <;> simp only [dfltV, reduceCtorEq] at h
  case FunctionType Ts U =>
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  cases A <;> simp only [isArrow, Bool.false_eq_true] at hA
  · cases hv with
    | base h => simp [baseV] at h
    | clo GT hGT σ Γ hb' hbd hval hag =>
      have hσ : ∀ T : Ty, erase (esubst (fun y => σ.lookup y) T) = erase T := fun T =>
        (tyAgree_erase hag T).symm.trans ((tyAgree_erase tyAgree_nil T).trans
          (by rw [esubst_nil, erase_erase]))
      rw [dfltE_tcS hσ hb] at hb'
      cases hb'
      simp only [param_types_dflt, erases_esubst hσ, erase, erase_erase]
  · cases hv with
    | base h => simp [baseV] at h

/-! ## Values with the codes of their function values -/

/-- The value `v'` of the query is the integer `j`, or a closure that applies it through a
dispatcher. -/
def CarriesCode (v' : Value) (j : Int) : Prop := v' = .IntV j ∨ ∃ h ps, v' = mkClo h ps j

theorem carriesCode_uniq {a b : Value} {i j : Int} (ha : CarriesCode a i) (hb : CarriesCode b j)
    (h : canonD a = canonD b) : i = j := by
  rcases ha with rfl | ⟨g, ps, rfl⟩ <;> rcases hb with rfl | ⟨g', ps', rfl⟩
  · simpa [canonD] using h
  · simp [canonD, mkClo] at h
  · simp [canonD, mkClo] at h
  · simp only [mkClo, canonD, Value.ClosureV.injEq, Expr.FunctionInvocation.injEq,
      List.cons.injEq, Expr.IntegerLiteral.injEq] at h
    exact h.2.1.2.2.1

/-- The value `v'` of the query is a tuple of the components `ys`, or a value of a datatype for
the tuples. -/
def TupleOf (v' : Value) (ys : List Value) : Prop := v' = .TupleV ys ∨ ∃ c tps, v' = .ADTV c tps ys

mutual
/-- The integers of the value `v'` of the query that `v` is lowered to stand for the function values
of `v` at the types of their places in the type of `v`: the components of tuples and the fields of
data. The other values are of first-order types. -/
inductive Coded (O : Oracle) (P : Program) (cd : Ty → Value → Int) : Ty → Value → Value → Prop where
  | fo {T : Ty} {v v' : Value} (h : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true) :
      Coded O P cd T v v'
  | fn {Ts : List Ty} {U : Ty} {v v' : Value}
      (h : ∀ j, CarriesCode v' j → CodeOf O P cd (.FunctionType Ts U) v j) :
      Coded O P cd (.FunctionType Ts U) v v'
  | tuple {Ts : List Ty} {xs ys : List Value} {v' : Value} (ht : TupleOf v' ys)
      (h : CodedL O P cd Ts xs ys) : Coded O P cd (.TupleType Ts) (.TupleV xs) v'
  | adt {s c c' : Id} {tps t t' Fs : List Ty} {xs ys : List Value}
      (hs : sortEq (pSs P) s = false) (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs)
      (h : CodedL O P cd (erase_all Fs) xs ys) :
      Coded O P cd (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)
/-- `Coded` position by position. -/
inductive CodedL (O : Oracle) (P : Program) (cd : Ty → Value → Int) :
    List Ty → List Value → List Value → Prop where
  | nil : CodedL O P cd [] [] []
  | cons {T : Ty} {Ts : List Ty} {v v' : Value} {vs vs' : List Value} (h : Coded O P cd T v v')
      (hs : CodedL O P cd Ts vs vs') : CodedL O P cd (T :: Ts) (v :: vs) (v' :: vs')
end

mutual
/-- In the place of a function value of `v` the value `v'` of the query holds an integer that is the
code of no function value of the type of the place, and the function value is the default one of
that type (`DfltAt`). -/
inductive DfltIn (O : Oracle) (P : Program) (cd : Ty → Value → Int) :
    Ty → Value → Value → Prop where
  | here {Ts : List Ty} {U : Ty} {v v' : Value} {j : Int} (hj : CarriesCode v' j)
      (h : DfltAt O P cd (.FunctionType Ts U) v j) : DfltIn O P cd (.FunctionType Ts U) v v'
  | tuple {Ts : List Ty} {xs ys : List Value} {v' : Value} (ht : TupleOf v' ys)
      (h : DfltInL O P cd Ts xs ys) : DfltIn O P cd (.TupleType Ts) (.TupleV xs) v'
  | adt {s c c' : Id} {tps t t' Fs : List Ty} {xs ys : List Value}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : DfltInL O P cd (erase_all Fs) xs ys) :
      DfltIn O P cd (.ADTType s tps) (.ADTV c t xs) (.ADTV c' t' ys)
/-- `DfltIn` at some position. -/
inductive DfltInL (O : Oracle) (P : Program) (cd : Ty → Value → Int) :
    List Ty → List Value → List Value → Prop where
  | head {T : Ty} {Ts : List Ty} {v v' : Value} {vs vs' : List Value} (h : DfltIn O P cd T v v') :
      DfltInL O P cd (T :: Ts) (v :: vs) (v' :: vs')
  | tail {T : Ty} {Ts : List Ty} {v v' : Value} {vs vs' : List Value}
      (h : DfltInL O P cd Ts vs vs') : DfltInL O P cd (T :: Ts) (v :: vs) (v' :: vs')
end

/-- Function values of one type that an integer stands for, the one at any type, and the other as its
code at their type, are of one class. -/
theorem csame_of_codes (hC : ClassCodes O P cd) {A : Ty} (hA : isArrow A = true) (hE : erase A = A)
    {u v : Value} {j : Int} (hu : ∃ T, CodeOf O P cd T u j) (hv : CodeOf O P cd A v j)
    (tu : TCV O P A u) (tv : TCV O P A v) : CSame O P A u v ∨ DfltAt O P cd A v j := by
  rcases hv with ⟨T', hT', hc⟩ | h
  · left
    obtain ⟨T, ⟨S, hS, hc'⟩ | ⟨hd, hn⟩⟩ := hu
    · obtain ⟨he, h⟩ := hC (hc'.trans hc.symm)
      rw [he, hT', hE] at h
      rcases h with rfl | h
      · exact .step (cstep_self fun _ _ => tcv_tr (tcv_oracle tu))
      · exact h
    · have he := dfltV_ty hd tu hA
      rw [erase_erase] at he
      exact absurd hc (hn T' v (hT'.trans (hE.trans he)) (he ▸ tv))
  · exact .inr h

theorem tcvl_length : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → xs.length = Ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp only [List.length_cons, tcvl_length h]

/-- Values of first-order types have no function values. -/
theorem codedL_fo {K : Id → Option Id} {C : Codes} {CT : DCodes} :
    ∀ {Ts : List Ty} {ks : List LK} {xs ys : List Value},
      foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true → TCVL O P Ts xs →
      VKs K C ks xs ys CT → CodedL O P cd Ts xs ys
  | [], ks, _, ys, _, .nil, h => by
    cases ks <;> cases ys <;> simp only [VKs] at h; exact .nil
  | T :: Ts, ks, x :: xs, ys, hT, .cons _ hx, h => by
    simp only [foTys, Bool.and_eq_true] at hT
    cases ks <;> cases ys <;> simp only [VKs] at h
    exact .cons (.fo hT.1) (codedL_fo hT.2 hx h.2)

/-! ## Values of one lowering are of one class -/

section Csame
variable {K : Id → Option Id}

/-- A closure of the input is lowered to an integer that stands for it, or to a closure that
applies this integer. -/
theorem vk_carries {C : Codes} {CT : DCodes} {k : LK} {ps : List Param} {b : Expr} {e : Env}
    {v' : Value} (h : VK K C k (.ClosureV ps b e) v' CT) :
    ∃ j B, CarriesCode v' j ∧ C j = some B ∧ B (.ClosureV ps b e) := by
  have vr : ∀ {C : Codes} {v'}, VR K C (.ClosureV ps b e) v' →
      ∃ j B, v' = .IntV j ∧ C j = some B ∧ B (.ClosureV ps b e) := fun h => by
    cases h with
    | prim h => simp [IsPrim] at h
    | code hj hb => exact ⟨_, _, rfl, hj, hb⟩
  cases k with
  | fn g n =>
    obtain ⟨j, qs, h, rfl, -⟩ := h
    obtain ⟨_, B, e, hj, hb⟩ := vr h
    cases e
    obtain ⟨⟨B', hB, hb'⟩, -⟩ := codesAt_inv hj hb
    exact ⟨j, B', .inr ⟨_, _, rfl⟩, hB, hb'⟩
  | data s => obtain ⟨j, B, h, hr⟩ := vr (vk_data.mp h).1; exact ⟨j, B, .inl h, hr⟩
  | code g => obtain ⟨j, B, h, hr⟩ := vr (vk_code.mp h).1; exact ⟨j, B, .inl h, hr⟩
  | int | prim | any | bool | bv | real | str =>
    obtain ⟨j, B, h, hr⟩ := vr h; exact ⟨j, B, .inl h, hr⟩
  | _ => simp [VK] at h

/-- `VR` position by position is `VK` at the kinds of any values. -/
theorem vks_of_vrs {C : Codes} {CT : DCodes} : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    VKs K C (List.replicate vs.length .any) vs vs' CT
  | _, _, .nil => by simp [VKs]
  | _, _, .cons h hs => by
    simp only [List.length_cons, List.replicate_succ, VKs]
    exact ⟨by simpa only [VK] using h, vks_of_vrs hs⟩

mutual
theorem like_symm : ∀ {k k' : LK}, k.like k' = true → k'.like k = true
  | .fn _ n, .fn _ n', h => by simp only [LK.like, beq_iff_eq] at h ⊢; exact h.symm
  | .fn g n, k', h => by cases k' <;> simp_all [LK.like, LK.eqB]
  | .tuple ks, k', h => by
    cases k' with
    | tuple ks' => simp only [LK.like] at h ⊢; exact likes_symm h
    | _ => simp [LK.like, LK.eqB] at h
  | .tupd c ks, k', h => by
    cases k' with
    | tupd c' ks' =>
      simp only [LK.like, Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨h.1.symm, likes_symm h.2⟩
    | _ => simp [LK.like, LK.eqB] at h
  | .int, _, h | .prim, _, h | .any, _, h | .data _, _, h | .code _, _, h | .wrap _, _, h
  | .bool, _, h | .set _, _, h | .map _ _, _, h | .mset _, _, h | .mmap _ _, _, h | .bv _ _, _, h
  | .char, _, h | .real, _, h | .unit, _, h | .sbv _, _, h | .fp _ _, _, h | .rm, _, h
  | .str, _, h => by obtain rfl := like_eq rfl h; exact h
theorem likes_symm : ∀ {ks ks' : List LK}, LK.likes ks ks' = true → LK.likes ks' ks = true
  | [], [], _ => rfl
  | k :: ks, k' :: ks', h => by
    simp only [LK.likes, Bool.and_eq_true] at h ⊢; exact ⟨like_symm h.1, likes_symm h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [LK.likes] at h
end

/-- Kinds are alike where they are those of any values. -/
theorem likes_replicate (n : Nat) :
    LK.likes (List.replicate n .any) (List.replicate n .any) = true := likes_refl _

/-- Tuples of one length are lowered, at kinds that are alike, to tuples, or to values of the
datatype of their kind, of the lowerings of their components at kinds that are alike. -/
theorem vk_tuples {C : Codes} {CT CT' : DCodes} {k k' : LK} (hl : k.like k' = true)
    {xs ys : List Value} (hn : xs.length = ys.length) {a b : Value}
    (h : VK K C k (.TupleV xs) a CT) (h' : VK K C k' (.TupleV ys) b CT') :
    ∃ ks ks' as bs, LK.likes ks ks' = true ∧ TupleOf a as ∧ TupleOf b bs ∧
      VKs K C ks xs as CT ∧ VKs K C ks' ys bs CT' := by
  have vr : ∀ {xs a}, VR K C (.TupleV xs) a → ∃ as, a = .TupleV as ∧ VRs K C xs as := fun h => by
    cases h with
    | prim h => simp [IsPrim] at h
    | tuple h => exact ⟨_, rfl, h⟩
  have vrs : VR K C (.TupleV xs) a → VR K C (.TupleV ys) b →
      ∃ ks ks' as bs, LK.likes ks ks' = true ∧ TupleOf a as ∧ TupleOf b bs ∧
        VKs K C ks xs as CT ∧ VKs K C ks' ys bs CT' := fun h h' => by
    obtain ⟨as, rfl, h1⟩ := vr h
    obtain ⟨bs, rfl, h2⟩ := vr h'
    exact ⟨_, _, as, bs, by rw [hn]; exact likes_replicate _, .inl rfl, .inl rfl, vks_of_vrs h1,
      vks_of_vrs h2⟩
  cases k with
  | data s => obtain rfl := like_eq (k := .data s) rfl hl; exact vrs (vk_data.mp h).1 (vk_data.mp h').1
  | code g => obtain rfl := like_eq (k := .code g) rfl hl; exact vrs (vk_code.mp h).1 (vk_code.mp h').1
  | int | prim | any | bool | bv | real | str =>
    obtain rfl := like_eq rfl hl
    simp only [VK] at h h'
    exact vrs h h'
  | tuple ks =>
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at hl
    cases a <;> simp only [VK] at h
    cases b <;> simp only [VK] at h'
    exact ⟨ks, _, _, _, hl, .inl rfl, .inl rfl, h, h'⟩
  | tupd c ks =>
    cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true, Bool.and_eq_true] at hl
    cases a <;> simp only [VK] at h
    cases b <;> simp only [VK] at h'
    exact ⟨ks, _, _, _, hl.2, .inr ⟨_, _, rfl⟩, .inr ⟨_, _, rfl⟩, h.2, h'.2⟩
  | fn g n =>
    obtain ⟨_, _, h, -⟩ := h
    cases h
  | _ => simp [VK] at h

/-- Data is lowered to data of the lowerings of its fields. -/
theorem vk_adt {C : Codes} {CT : DCodes} {k : LK} {c : Id} {t : List Ty} {xs : List Value}
    {a : Value} (h : VK K C k (.ADTV c t xs) a CT) :
    ∃ c' t' as, a = .ADTV c' t' as ∧ K c = some c' ∧ VRs K C xs as := by
  have vr : VR K C (.ADTV c t xs) a → ∃ c' t' as, a = .ADTV c' t' as ∧ K c = some c' ∧
      VRs K C xs as := fun h => by
    cases h with
    | prim hp => simp [IsPrim] at hp
    | adt hk hs => exact ⟨_, _, _, rfl, hk, hs⟩
  cases k with
  | data s => exact vr (vk_data.mp h).1
  | code g => exact vr (vk_code.mp h).1
  | int | prim | any | bool | bv | real | str => simp only [VK] at h; exact vr h
  | fn g n =>
    obtain ⟨_, _, h, -⟩ := h
    cases h
  | _ => simp [VK] at h

theorem tupleOf_canonD {a b : Value} {as bs : List Value} (ha : TupleOf a as) (hb : TupleOf b bs)
    (h : canonD a = canonD b) : canonDs as = canonDs bs := by
  rcases ha with rfl | ⟨c, t, rfl⟩ <;> rcases hb with rfl | ⟨c', t', rfl⟩ <;>
    simp_all [canonD]

/-- The components of a tuple that is lowered to it are determined by a value of the query. -/
theorem tupleOf_uniq {a : Value} {as bs : List Value} (ha : TupleOf a as) (hb : TupleOf a bs) :
    as = bs := by
  rcases ha with rfl | ⟨c, t, rfl⟩ <;> rcases hb with h | ⟨c', t', h⟩ <;> cases h <;> rfl

/-- First-order values that aren't tuples, lowered at kinds that are alike to values of one normal
form, are of one class. -/
theorem csame_of_fo (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {C : Codes}
    {CT CT' : DCodes} {T : Ty} (hT : foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true)
    {k k' : LK} (hl : k.like k' = true) {u v a b : Value} (hn : ∀ xs, u ≠ .TupleV xs)
    (tu : TCV O P T u) (tv : TCV O P T v) (hu : VK K C k u a CT) (hv : VK K C k' v b CT')
    (h : canonD a = canonD b) : CSame O P T u v := by
  have wu := tr_valTy (tcv_tr tu)
  have wv := tr_valTy (tcv_tr tv)
  have fu := foV_of_val hT wu
  have fv := foV_of_val hT wv
  suffices hc : canonD u = canonD v from
    .step ⟨fun _ _ => tcv_tr (tcv_oracle tu), fun _ _ => tcv_tr (tcv_oracle tv),
      .inl fun _ _ => ⟨.perm hT wu wv hc, .perm hT wv wu hc.symm⟩⟩
  cases hk : k.noFn with
  | true =>
    obtain rfl := like_eq hk hl
    exact (vk_canonD hK hk hu hv fu fv).mpr h
  | false =>
    cases k <;> simp only [LK.noFn, reduceCtorEq] at hk
    case fn g n =>
      cases k' <;> simp only [LK.like, LK.eqB, Bool.false_eq_true] at hl
      obtain ⟨i, ps, hu, rfl, -⟩ := hu
      obtain ⟨j, qs, hv, rfl, -⟩ := hv
      obtain rfl := carriesCode_uniq (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩) h
      cases hu with
      | prim => cases hv with
        | prim => rfl
        | code => cases fv with | prim h => simp [IsPrim] at h
      | code => cases fu with | prim h => simp [IsPrim] at h
    all_goals
      cases u <;> simp only [VK] at hu
      exact absurd rfl (hn _)

mutual
/-- **Values of one type that are lowered to one value are of one class**, also with function values
in the components of tuples and in the fields of data, which are lowered to their codes at any
type. The integers of the second one stand for its function values at the types of their places; one
of them may do so as the code of no function value of its type, for the default one. -/
theorem coded_csame (hC : ClassCodes O P cd)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {CT CT' : DCodes} :
    ∀ (u : Value) {T : Ty} {k k' : LK} {v a b : Value}, erase T = T → k.like k' = true →
      TCV O P T u → TCV O P T v → VK K (codesT O P cd) k u a CT →
      VK K (codesT O P cd) k' v b CT' → Coded O P cd T v b → canonD a = canonD b →
      CSame O P T u v ∨ DfltIn O P cd T v b
  | .TupleV xs, T, k, k', v, a, b, hE, hl, tu, tv, hu, hv, hd, hc => by
    obtain ⟨Ts, rfl⟩ : ∃ Ts, T = .TupleType Ts := by
      cases tu with
      | base h => cases T <;> simp [baseV] at h
      | tuple => exact ⟨_, rfl⟩
      | refine => exact absurd hE (erase_ne_refine _ _ _ _)
    simp only [erase, Ty.TupleType.injEq] at hE
    obtain ⟨_, e, tus⟩ := tcv_tuple tu; cases e
    obtain ⟨ys, rfl, tvs⟩ := tcv_tuple tv
    obtain ⟨ks, ks', as, bs, hls, ha, hb, hus, hvs⟩ := vk_tuples hl
      ((tcvl_length tus).trans (tcvl_length tvs).symm) hu hv
    have hds : CodedL O P cd Ts ys bs := by
      cases hd with
      | fo h => exact codedL_fo (by simpa only [foTy] using h) tvs hvs
      | tuple ht h => rwa [tupleOf_uniq hb ht]
    exact (codeds_csame hC hK xs hE hls tus tvs hus hvs hds (tupleOf_canonD ha hb hc)).imp csame_tuple
      (.tuple hb)
  | .ADTV c t xs, T, k, k', v, a, b, hE, hl, tu, tv, hu, hv, hd, hc => by
    cases hd with
    | fo h => exact .inl (csame_of_fo hK h hl (fun _ => by simp) tu tv hu hv hc)
    | fn => obtain ⟨_, _, _, h⟩ := tcv_closure tu; cases h
    | tuple => obtain ⟨_, h, -⟩ := tcv_tuple tu; cases h
    | @adt s c1 c1' tps t1 t1' Fs ys bs hs hF hds =>
      obtain ⟨_, _, Fs1, e, hF1, tus⟩ := tcv_adt tu; cases e
      obtain ⟨_, _, Fs2, e, hF2, tvs⟩ := tcv_adt tv; cases e
      cases hF.symm.trans hF2
      obtain ⟨c', t', as, rfl, hKu, hus⟩ := vk_adt hu
      obtain ⟨_, _, _, e, hKv, hvs⟩ := vk_adt hv; cases e
      simp only [canonD, Value.ADTV.injEq] at hc
      obtain ⟨rfl, -, hc⟩ := hc
      cases hK _ _ _ hKu hKv
      cases hF.symm.trans hF1
      have hn := (tcvl_length tus).trans (tcvl_length tvs).symm
      exact (codeds_csame hC hK (CT := CT) (CT' := CT') xs (erase_all_erase_all _)
        (by rw [hn]; exact likes_replicate _) tus tvs (vks_of_vrs hus) (vks_of_vrs hvs) hds hc).imp
          (csame_adt hF hs) (.adt hF)
  | .ClosureV ps b0 e, T, k, k', v, a, b, hE, hl, tu, tv, hu, hv, hd, hc => by
    cases hd with
    | fo h => exact .inl (csame_of_fo hK h hl (fun _ => by simp) tu tv hu hv hc)
    | tuple => obtain ⟨_, h, -⟩ := tcv_tuple tu; cases h
    | adt => obtain ⟨_, _, _, h, -⟩ := tcv_adt tu; cases h
    | fn h =>
      obtain ⟨qs, b1, e1, rfl⟩ := tcv_closure tv
      obtain ⟨i, B, hi, hB, hb⟩ := vk_carries hu
      obtain ⟨j, B', hj, -, -⟩ := vk_carries hv
      obtain rfl := carriesCode_uniq hi hj hc
      cases hB
      exact (csame_of_codes hC rfl hE hb (h _ hj) tu tv).imp id (.here hj)
  | .IntV _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .BoolV _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .UnitV, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .CharV _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .RealV _ _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .StringV _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .BVV _ _ _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .FPV _ _ _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .RoundingModeV _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .GenericV _ _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .SetV _ _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .BagV _ _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .MapV _ _ _ _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc
  | .PropV _ _, _, _, _, _, _, _, hE, hl, tu, tv, hu, hv, hd, hc => by
    cases hd with
    | fo h => exact .inl (csame_of_fo hK h hl (fun _ => by simp) tu tv hu hv hc)
    | tuple => obtain ⟨_, h, -⟩ := tcv_tuple tu; cases h
    | adt => obtain ⟨_, _, _, h, -⟩ := tcv_adt tu; cases h
    | fn => obtain ⟨_, _, _, h⟩ := tcv_closure tu; cases h
/-- `coded_csame` position by position. -/
theorem codeds_csame (hC : ClassCodes O P cd)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {CT CT' : DCodes} :
    ∀ (us : List Value) {Ts : List Ty} {ks ks' : List LK} {vs as bs : List Value},
      erase_all Ts = Ts → LK.likes ks ks' = true → TCVL O P Ts us → TCVL O P Ts vs →
      VKs K (codesT O P cd) ks us as CT → VKs K (codesT O P cd) ks' vs bs CT' →
      CodedL O P cd Ts vs bs → canonDs as = canonDs bs →
      RelTs (CSame O P) Ts us vs ∨ DfltInL O P cd Ts vs bs
  | [], _, _, _, _, _, _, _, _, tu, tv, _, _, _, _ => by
    cases tu; cases tv; exact .inl trivial
  | u :: us, T :: Ts, k :: ks, k' :: ks', v :: vs, a :: as, b :: bs, hE, hl, tu, tv, hu, hv, hd,
      hc => by
    simp only [erase_all, List.cons.injEq] at hE
    simp only [LK.likes, Bool.and_eq_true] at hl
    simp only [VKs] at hu hv
    simp only [canonDs, List.cons.injEq] at hc
    cases tu with | cons tu tus => cases tv with | cons tv tvs => cases hd with | cons hd hds =>
    rcases coded_csame hC hK u hE.1 hl.1 tu tv hu.1 hv.1 hd hc.1 with h | h
    · exact (codeds_csame hC hK us hE.2 hl.2 tus tvs hu.2 hv.2 hds hc.2).imp (⟨h, ·⟩) .tail
    · exact .inr (.head h)
  | _ :: _, [], _, _, _, _, _, _, _, tu, _, _, _, _, _ => by cases tu
  | _ :: _, _ :: _, _, _, [], _, _, _, _, _, tv, _, _, _, _ => by cases tv
  | _ :: _, _ :: _, [], _, _ :: _, _, _, _, _, _, _, hu, _, _, _
  | _ :: _, _ :: _, _ :: _, _, _ :: _, [], _, _, _, _, _, hu, _, _, _ => by simp [VKs] at hu
  | _ :: _, _ :: _, _ :: _, [], _ :: _, _ :: _, _, _, _, _, _, _, hv, _, _
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, hv, _, _ => by
    simp [VKs] at hv
end

end Csame

/-! ## The lowerings that hold the codes of the function values -/

section Lower
variable {G : Ty → Prop}

/-- The types of `G` are first-order, or those of functions, or of tuples and of data, without an
equality of its own, whose components and fields are of types of `G`. -/
def Holds (P : Program) (G : Ty → Prop) : Prop :=
  ∀ T, G T → foTy (pSs P) (foSorts (pCs P) (pSs P)) T = true ∨ match T with
    | .FunctionType _ _ => True
    | .TupleType Ts => ∀ U ∈ Ts, G U
    | .ADTType s tps => sortEq (pSs P) s = false ∧
      ∀ c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ U ∈ erase_all Fs, G U
    | _ => False

mutual
/-- The lowering of a value along its type (`lowerT`) holds the codes of its function values at the
types of their places. -/
theorem coded_lowerT (hG : Holds P G) (K : Id → Option Id) : ∀ (T : Ty) (v : Value), G (erase T) →
    TCV O P (erase T) v → Coded O P cd (erase T) v (lowerT (pCs P) (pSs P) cd K T v)
  | .RefinementType x T p, v, hT, hv => by
    simp only [erase, lowerT] at hT hv ⊢; exact coded_lowerT hG K T v hT hv
  | .FunctionType Ts U, v, _, hv => by
    simp only [erase] at hv ⊢
    obtain ⟨ps, b, e, rfl⟩ := tcv_closure hv
    simp only [lowerT]
    refine .fn fun j hj => .inl ⟨.FunctionType Ts U, by simp only [erase, erase_all_erase_all, erase_erase], ?_⟩
    exact carriesCode_uniq (.inl rfl) hj rfl
  | .PiType ps U, v, _, hv => by
    simp only [erase] at hv ⊢
    obtain ⟨qs, b, e, rfl⟩ := tcv_closure hv
    simp only [lowerT, lowerV]
    refine .fn fun j hj => .inl ⟨.PiType ps U, by simp only [erase, erase_all_erase_params, erase_erase], ?_⟩
    exact carriesCode_uniq (.inl rfl) hj rfl
  | .TupleType Ts, v, hT, hv => by
    simp only [erase] at hT hv ⊢
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple hv
    rcases hG _ hT with h | h
    · exact .fo h
    · simp only [lowerT]
      exact .tuple (.inl rfl) (codedL_lowerTs hG K Ts xs h hx)
  | .SigmaType ps U, v, hT, hv => by
    simp only [erase] at hT hv ⊢
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple hv
    rcases hG _ hT with h | h
    · exact .fo h
    · simp only [lowerT]
      have he : erase_all (append_types (erase_params ps) [erase U]) =
          append_types (erase_params ps) [erase U] := by
        rw [erase_all_append, erase_all_erase_params]; simp only [erase_all, erase_erase]
      have := codedL_lowerTs hG K (append_types (erase_params ps) [erase U]) xs (by rwa [he])
        (by rwa [he])
      rw [he] at this
      exact .tuple (.inl rfl) this
  | .ADTType s tps, v, hT, hv => by
    simp only [erase] at hT hv ⊢
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt hv
    rcases hG _ hT with h | h
    · exact .fo h
    · cases hc : ctorTys (pCs P) (pSs P) s tps c with
      | none => rw [ctorTys_erase_none hc] at hF; cases hF
      | some Fs0 =>
        obtain ⟨Fs1, h1, he⟩ := ctorTys_erase hc
        cases hF.symm.trans h1
        have hf := h.2 _ _ hF
        rw [he] at hx hf
        simp only [lowerT, hc]
        exact .adt h.1 hF (by rw [he]; exact codedL_lowerTs hG K Fs0 xs hf hx)
  | .IntegerType, v, hT, _ | .BooleanType, v, hT, _ | .UnitType, v, hT, _ | .CharType, v, hT, _
  | .RealType, v, hT, _ | .StringType, v, hT, _ | .BVType _ _, v, hT, _ | .FPType _ _, v, hT, _
  | .RoundingModeType, v, hT, _ | .TypeParameter _, v, hT, _ | .SetType _, v, hT, _
  | .BagType _, v, hT, _ | .MapType _ _, v, hT, _ | .PropType, v, hT, _ => by
    simp only [erase] at hT ⊢
    rcases hG _ hT with h | h
    · exact .fo h
    · exact h.elim
termination_by T v => (sizeOf v, sizeOf T)
/-- `coded_lowerT` position by position. -/
theorem codedL_lowerTs (hG : Holds P G) (K : Id → Option Id) : ∀ (Ts : List Ty) (vs : List Value),
    (∀ U ∈ erase_all Ts, G U) → TCVL O P (erase_all Ts) vs →
      CodedL O P cd (erase_all Ts) vs (lowerTs (pCs P) (pSs P) cd K Ts vs)
  | [], _, _, h => by
    simp only [erase_all] at h ⊢; cases h; simp only [lowerTs, lowerVs]; exact .nil
  | T :: Ts, _, hT, h => by
    simp only [erase_all] at hT h ⊢
    cases h with | cons h hs =>
    simp only [lowerTs]
    exact .cons (coded_lowerT hG K T _ (hT _ (.head _)) h)
      (codedL_lowerTs hG K Ts _ (fun U hU => hT U (.tail _ hU)) hs)
termination_by Ts vs => (sizeOf vs, sizeOf Ts)
end

end Lower

/-! ## The data of the link -/

section Link
variable {R : InputRead} {L : Link} {S : List Id}

mutual
/-- Data of the sorts `S` (`CloSorts`), with function values in its fields, that is lowered at the
codes of the link holds the codes of its function values at the types of their fields. -/
theorem coded_of_clo (hS : L.CloSorts R S) {K : Id → Option Id}
    (hKs : ∀ c, K c = (L.sig R).ctors c) : ∀ (x : Value) (U : Ty) {a : Value},
      plainField S (L.instTargs R) U = true → OfTy R.ctors R.sorts U x →
      TCV O R.program (erase U) x → VR K (codesT O R.program cd) x a →
      DF (linkCT O cd R L) (fieldKindOfTy U) x a → Coded O R.program cd (erase U) x a
  | x, .RefinementType z T p, a, hp, hx, ht, ha, hd => by
    rw [erase_refinement] at ht ⊢
    cases hx with | refine hx => exact coded_of_clo hS hKs x T hp hx ht ha hd
  | x, .IntegerType, a, _, _, _, _, _ | x, .BooleanType, a, _, _, _, _, _ => by
    simp only [erase]; exact .fo rfl
  | .ADTV c0 tps0 xs, .ADTType s Us, a, hp, hx, ht, ha, hd => by
    simp only [plainField, List.contains_iff_mem, Bool.and_eq_true] at hp
    obtain ⟨hs, hU⟩ := hp
    cases tysEqB_eq hU
    obtain ⟨tparams, inv, hsl, hlen, herase, hcs⟩ := hS s hs
    cases hx with
    | @adt _ _ _ fsx _ _ _ _ hcx hsx hlx hvx _ hex =>
    rw [hsl] at hsx
    cases hsx
    cases ha with
    | prim h => simp [IsPrim] at h
    | @adt _ c' _ tps' _ as hKx hrx =>
    rw [hKs] at hKx
    simp only [erase, herase] at ht ⊢
    have hF : ctorTys (pCs R.program) (pSs R.program) s (L.instTargs R s) c0 = some _ :=
      show ctorTys R.ctors R.sorts s _ c0 = _ by
        simp only [ctorTys, hcx, hsl, hlen, beq_self_eq_true, Bool.and_self, ite_true]; rfl
    have heq : sortEq (pSs R.program) s = false :=
      show sortEq R.sorts s = false by simp [sortEq, hsl]
    obtain ⟨_, _, _, e, hF', hts⟩ := tcv_adt ht
    cases e
    cases hF.symm.trans hF'
    have hdf : DFs (linkCT O cd R L)
        ((Inox.Simplified.substParams (tparams.zip (L.instTargs R s)) fsx).map (L.fieldKind R))
          xs as ∨ any_has_closure xs = false := by
      cases hd with
      | other _ _ h => exact absurd rfl (h s)
      | dataNo h => exact (h _ _ _ _ _ _ rfl rfl).elim
      | noClo h => exact .inr h
      | data hk hds =>
        have hk' : (L.sig R).kinds c0 = some (s, L.instTargs R s,
            (Inox.Simplified.substParams (tparams.zip (L.instTargs R s)) fsx).map
              (L.fieldKind R)) := by
          rw [← instFieldsA_of hsl, ← instFields_eq]
          have hκ : L.κ.lookup c0 = some _ := hKx
          simp only [Link.sig, hκ, hcx]
        simp only [linkCT, hk', Option.map_some, Option.some.injEq] at hk
        subst hk
        exact .inl hds
    exact .adt heq hF (codeds_of_clo hS hKs xs _ _
      (hcs _ _ (Inox.Simplified.lookup_ctor_mem hcx).1) hvx hts hrx hdf)
  | .IntV _, .ADTType _ _, _, _, hx, _, _, _ | .BoolV _, .ADTType _ _, _, _, hx, _, _, _ =>
    nomatch hx
  | _, .UnitType, _, hp, _, _, _, _ | _, .CharType, _, hp, _, _, _, _
  | _, .RealType, _, hp, _, _, _, _ | _, .StringType, _, hp, _, _, _, _
  | _, .BVType _ _, _, hp, _, _, _, _ | _, .FPType _ _, _, hp, _, _, _, _
  | _, .RoundingModeType, _, hp, _, _, _, _ | _, .TypeParameter _, _, hp, _, _, _, _
  | _, .TupleType _, _, hp, _, _, _, _ | _, .SetType _, _, hp, _, _, _, _
  | _, .BagType _, _, hp, _, _, _, _ | _, .MapType _ _, _, hp, _, _, _, _
  | _, .FunctionType _ _, _, hp, _, _, _, _ | _, .PropType, _, hp, _, _, _, _
  | _, .PiType _ _, _, hp, _, _, _, _ | _, .SigmaType _ _, _, hp, _, _, _, _ => by
    simp [plainField] at hp
termination_by x U => (sizeOf x, sizeOf U)
/-- `coded_of_clo` of the fields of a constructor. -/
theorem codeds_of_clo (hS : L.CloSorts R S) {K : Id → Option Id}
    (hKs : ∀ c, K c = (L.sig R).ctors c) :
    ∀ (xs : List Value) (σ : List (Id × Ty)) (fs : List Param) {as : List Value},
      (∀ f T, Param.Param f T ∈ fs → L.CloField R S σ f T) →
      OfTys R.ctors R.sorts (Inox.Simplified.substParams σ fs) xs →
      TCVL O R.program (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) xs →
      VRs K (codesT O R.program cd) xs as →
      (DFs (linkCT O cd R L) ((Inox.Simplified.substParams σ fs).map (L.fieldKind R)) xs as ∨
        any_has_closure xs = false) →
      CodedL O R.program cd (erase_all ((param_types fs).map (esubst fun x => σ.lookup x))) xs as
  | [], σ, [], as, _, _, _, ha, _ => by
    cases ha; simp only [param_types, List.map_nil, erase_all]; exact .nil
  | x :: xs, σ, .Param f T :: fs, as, hf, hx, ht, ha, hd => by
    simp only [Inox.Simplified.substParams, param_types, List.map_cons, erase_all] at hx ht hd ⊢
    cases hx with | cons hx hxs => cases ht with | cons ht hts =>
    cases ha with | @cons _ a0 _ as0 ha has =>
    have hd1 : DF (linkCT O cd R L) (L.fieldKind R (.Param f (Inox.Simplified.substTy σ T))) x a0 ∧
        (DFs (linkCT O cd R L) ((Inox.Simplified.substParams σ fs).map (L.fieldKind R)) xs as0 ∨
          any_has_closure xs = false) := by
      rcases hd with hd | hd
      · cases hd with | cons h hs => exact ⟨h, .inl hs⟩
      · simp only [any_has_closure, Bool.or_eq_false_iff] at hd
        exact ⟨.noClo hd.1, .inr hd.2⟩
    refine .cons ?_ (codeds_of_clo hS hKs xs σ fs (fun g U hm => hf g U (by simp [hm])) hxs hts
      has hd1.2)
    rcases hf f T (by simp) with ⟨hpf, he⟩ | ⟨harr, g, U, hg, hU, he⟩
    · rw [fieldKind_nfn L R (nfn_of_plainField hpf), fieldKindOf] at hd1
      rw [← he] at ht ⊢
      exact coded_of_clo hS hKs x _ hpf hx ht ha hd1.1
    · rw [fieldKind_subst L R harr, hg] at hd1
      have hdT : erase (L.dTy R g) = erase (esubst (fun x => σ.lookup x) T) := by
        rw [← he]; simp [Link.dTy, hU]
      obtain ⟨Ts, V, hA⟩ : ∃ Ts V, erase (esubst (fun x => σ.lookup x) T) = .FunctionType Ts V := by
        cases T <;> simp only [isArrow, Bool.false_eq_true] at harr <;>
          simp only [esubst, erase] <;> exact ⟨_, _, rfl⟩
      rw [hA] at ht hdT ⊢
      obtain ⟨ps, b, e, rfl⟩ := tcv_closure ht
      refine .fn fun j hj => ?_
      obtain ⟨i, hi, h⟩ := vk_codeOf (.inl rfl) (vk_code.mpr ⟨ha, .inr hd1.1⟩)
      have hc : CarriesCode a0 i := h.imp And.left fun ⟨qs, h⟩ => ⟨_, qs, h⟩
      obtain rfl := carriesCode_uniq hc hj rfl
      refine codeOf_erase ?_ hi
      rw [hdT, ← hA, erase_erase]
  | [], _, .Param _ _ :: _, _, _, hx, _, _, _ => by
    simp only [Inox.Simplified.substParams] at hx; cases hx
  | _ :: _, _, [], _, _, hx, _, _, _ => by
    simp only [Inox.Simplified.substParams] at hx; cases hx
termination_by xs _ _ => (sizeOf xs, 0)
end

end Link

/-! ## Arguments of any type -/

section Param
variable [FunTyping]
attribute [local instance] FunCodes.classes

/-- The lowering of a value determines its typing at a type with contracts at any depth that isn't
itself one of functions, also where function values are in the components of its tuples and in the
fields of its data: the integers that `v` is lowered to stand for its function values at the types
of their places. The alternative is that one of them stands for the default function value of its
type, as the code of none. The lowerings of the values of the type are of a type `A` of the
query. -/
theorem lowDecides_coded {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) (hO : O.Sound) (hTW : O.TypingWF P) {opn : Bool}
    (hX : opn = true → ¬IsExt P) (hC : ClassCodes O P cd) {K : Id → Option Id}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {CT : DCodes}
    {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) {Γ : List (Id × Ty)}
    {vars : List Binding}
    (hE : ∀ x T a, ibVarTy Γ x = some T → lookup_var vars x = .Ok a → TCV O P (erase T) a)
    {k : LK} {T A : Ty} (hT : CtOk P GT true opn true true Γ T)
    (htc : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ k' u u', k.like k' = true → O.has_type P (.Env [] vars) u T = true →
      VK K (codesT O P cd) k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type P (.Env [] vars) v (erase T) = true) (hv' : HasV D v' A)
    (hvk : VK K (codesT O P cd) k v v' CT) (hd : Coded O P cd (erase T) v v') :
    LowDecides D O P K (codesT O P cd) (.Env [] vars) k T v v' ∨
      DfltIn O P cd (erase T) v v' := by
  refine Classical.or_iff_not_imp_right.mpr fun hn k' u u' hl hu he => ?_
  have tu := tcv_of_type hO hTW htc hu.1
  have tv := tcv_of_type hO hTW (T := erase T) (by rwa [erase_erase]) hv
  rw [erase_erase] at tv
  have hu' := hlow k' u u' hl hu.1 hu.2
  have hc := (trV_canonD hD hu' hv' (foV_qArg hD hS _ _ hA hu') (foV_qArg hD hS _ _ hA hv')).mp he
  have h := (coded_csame hC hK u (erase_erase T) (like_symm hl) tu tv hu.2 hvk hd hc).resolve_right hn
  exact has_type_of_csame hO hTW hX hGT hE hT h tv hu.1 hv

/-- **What a type check says of an argument that holds function values.** An argument of a type
that no dispatcher of the link applies the values of, such as one of tuples or of data with function
values in it, at whose lowering the typing symbol of the type is `true`, is of the type, or one of
the function values in it is lowered to an integer that is the code of none. -/
theorem param_typed_coded {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) (hO : O.Sound) (hTW : O.TypingWF R.program) {opn : Bool}
    (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd) {K : Id → Option Id}
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d) {CT : DCodes}
    {gt : List Instance} (hgt : instances_ok R.program gt gt = true) {vars : List Binding}
    {k : LK} {T A : Ty} (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) opn T = true)
    (hg : (fnTyGraph (L.cg R) T).isNone = true)
    (htc : tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ k' u u', k.like k' = true → O.has_type R.program (.Env [] vars) u T = true →
      VK K (codesT O R.program cd) k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hv' : HasV D v' A) (hvk : VK K (codesT O R.program cd) k v v' CT)
    (hd : Coded O R.program cd (erase T) v v')
    (h : typingGS D O R.program K (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] vars) k T
      [v'] = .Ok (.BoolV true)) :
    O.has_type R.program (.Env [] vars) v T = true ∨ DfltIn O R.program cd (erase T) v v' := by
  rw [fnCodes_none hg] at h
  exact (lowDecides_coded hD hS hO hTW hX hC hK (gtOk_of_instances_ok hgt) (Γ := [])
    (fun _ _ _ hx => by simp [ibVarTy] at hx) (ctOk_sound hT) htc hA hlow hv hv' hvk hd).imp_left
      (typed_of_typingGS · h)

/-- `param_typed_coded` for data of the sorts of the link whose fields of function values each have a
dispatcher (`Link.cloArg`), at the codes of the link: they are those of the types of the fields. -/
theorem param_typed_data {R : InputRead} {L : Link} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) (hO : O.Sound) (hTW : O.TypingWF R.program) {opn : Bool}
    (hX : opn = true → ¬IsExt R.program) (hC : ClassCodes O R.program cd)
    (hK : ∀ c d c', (L.sig R).ctors c = some c' → (L.sig R).ctors d = some c' → c = d)
    (hcl : L.CloSorts R (L.cloSorts R)) {gt : List Instance}
    (hgt : instances_ok R.program gt gt = true) {vars : List Binding} {T A : Ty}
    (hT : ctOk R.ctors R.sorts (instL gt) (totalFns R.program) opn T = true)
    (hg : (fnTyGraph (L.cg R) T).isNone = true) (hcA : L.cloArg R (erase T) = true)
    (htc : tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase T) = true) (hA : qArg S A = true)
    (hlow : ∀ k' u u', (fieldKindOfTy (erase T)).like k' = true →
      O.has_type R.program (.Env [] vars) u T = true →
        VK (L.sig R).ctors (codesT O R.program cd) k' u u' → HasV D u' A)
    {v v' : Value} (hv : O.has_type R.program (.Env [] vars) v (erase T) = true)
    (hv' : HasV D v' A)
    (hvk : VK (L.sig R).ctors (codesT O R.program cd) (fieldKindOfTy (erase T)) v v'
      (linkCT O cd R L))
    (h : typingGS D O R.program (L.sig R).ctors (L.fnCodes O cd R (codesT O R.program cd) T)
      (.Env [] vars) (fieldKindOfTy (erase T)) T [v'] = .Ok (.BoolV true)) :
    O.has_type R.program (.Env [] vars) v T = true ∨ DfltIn O R.program cd (erase T) v v' := by
  refine param_typed_coded hD hS hO hTW hX hC hK hgt hT hg htc hA hlow hv hv' hvk ?_ h
  obtain ⟨s, Us, hTs, hs, he, rfl⟩ := cloArg_spec hcl hcA
  have tv := tcv_of_type hO hTW (T := erase T) (by rw [erase_erase]; exact htc) hv
  have hp : plainField (L.cloSorts R) (L.instTargs R) (erase T) = true := by
    rw [hTs] at hcA ⊢
    simpa only [plainField, Link.cloArg] using hcA
  have hvk' := hvk
  rw [hTs] at hvk'
  obtain ⟨hr, hd⟩ := vk_data.mp hvk'
  have := coded_of_clo hcl (fun _ => rfl) v (erase T) hp (ofTy_of_tcv tv) tv hr
    (by rw [hTs]; exact hd.resolve_left (by simp [linkCT]))
  rwa [erase_erase] at this

end Param

end Inox.Joined
