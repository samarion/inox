/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagStages
import Inox.ArgTyping
import Inox.ElemTyping

/-!
# The hypotheses on the elements of bags can be met

The theorem of the encoding (`Encodes`) is about a relation `R i` of the elements `i` of bags to what
the encoder makes of them and an equality `E i` on these elements, with the hypotheses of `Base`.
`base_exists` gives both, for elements that hold no functions: integers, values of a type parameter,
tuples, sets, maps and bags of such elements, and values of sorts that hold these, such as a sort of
trees that hold bags of trees. So the hypotheses don't contradict each other, and none but those on
the definitions of the programs is left to a user of the theorem.

`R i` relates the values of the kind of the elements that are the same up to the bags in them
(`elems`), and `E i` is the equality of the program of the input (`veq`). The types of elements that
quantifiers range over (`S.quant`) are type parameters, types without bags, and bags, sets, maps and
tuples of these (`ElemOf`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section
variable {O : Oracle} {Ps P Q : Program} {N : Names} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
  {inv bi eq b1 b2 : Id}

open Inox.Local in
/-- A type of elements that quantifiers may range over, with the kind of its values: a type
parameter, whose values are integers, a type without refinements nor bags whose sorts with type
arguments are of `oks`, or a type of bags, sets, maps or tuples of these. The elements `i` of bags are
of the type `T0 i`, and their values of the kind `κ i`. -/
inductive ElemOf (S : Sig) (N : Names) (oks : Id → Bool) (T0 : Nat → Ty) (κ : Nat → Kind) :
    Ty → Kind → Prop where
  | tparam (a : Id) : ElemOf S N oks T0 κ (.TypeParameter a) .int
  | pure {T : Ty} (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] T)
      (hb : encTy N T = T) (hp : plainTy oks (fun _ => true) T = true) :
      ElemOf S N oks T0 κ T (pureKind S.paramKind T)
  | elem {i : Nat} (h : ElemOf S N oks T0 κ (T0 i) (κ i)) (hi : inhKind (κ i) = true) :
      ElemOf S N oks T0 κ (T0 i) (.elem i)
  | bag {i : Nat} (h : ElemOf S N oks T0 κ (T0 i) (κ i)) :
      ElemOf S N oks T0 κ (.BagType (T0 i)) (.bag i)
  | set {A : Ty} {k : Kind} (h : ElemOf S N oks T0 κ A k) (hk : Fo S k) :
      ElemOf S N oks T0 κ (.SetType A) (.set k)
  | map {A B : Ty} {kk kv : Kind} (hA : ElemOf S N oks T0 κ A kk) (hB : ElemOf S N oks T0 κ B kv)
      (hk : Fo S kk) : ElemOf S N oks T0 κ (.MapType A B) (.map kk kv)
  | tupleNil : ElemOf S N oks T0 κ (.TupleType []) (.tuple [])
  | tupleCons {t : Ty} {ts : List Ty} {k : Kind} {ks : List Kind} (h : ElemOf S N oks T0 κ t k)
      (hr : ElemOf S N oks T0 κ (.TupleType ts) (.tuple ks)) :
      ElemOf S N oks T0 κ (.TupleType (t :: ts)) (.tuple (k :: ks))

open Inox.Local in
/-- No sort is plain by assumption. -/
theorem plainSorts_none (Q : Program) : PlainSorts Q fun _ => false := by
  cases Q
  exact ⟨by simp, by simp⟩

open Inox.Local in
/-- The typing of the values of a plain type is that of a type of elements, in a program where it
is well-founded. -/
theorem elemTy_of_plain (hO : O.Sound) {oks : Id → Bool} (hP : PlainSorts Q oks) {T0 : Ty}
    (he : erase T0 = T0) (hp : plainTy oks (fun _ => true) T0 = true)
    (hw : ∀ v, O.WF (.has_type Q (.Env [] []) v T0)) : ElemTy O Q T0 := by
  have key : ∀ tenv vars T v, O.resolve tenv T = T0 →
      O.Det (.has_type Q (.Env tenv vars) v T) (O.has_type Q (.Env [] []) v T0) :=
    fun tenv vars T v hr =>
      (det_has_type_resolved hO hP (w' := []) hr hp _).2 (hO.det_answer (hw v))
  exact ⟨he, Inox.Bridge.resolve_empty hO T0, fun tenv vars T v hr => ⟨_, key tenv vars T v hr⟩,
    fun tenv vars T v hr => hO.det (key tenv vars T v hr)⟩

theorem erase_ne_refine : ∀ (t : Ty) {x : Id} {u : Ty} {p : Expr}, erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, _, _, _ => by simpa only [erase] using erase_ne_refine t
  | .TypeParameter _, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _ | .BagType _, _, _, _
  | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ | .IntegerType, _, _, _ | .BooleanType, _, _, _
  | .UnitType, _, _, _ | .CharType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _
  | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .PropType, _, _, _ => by simp [erase]

theorem pow2_pos (n : Int) : 0 < pow2 n := by
  rw [pow2]
  split
  · decide
  · have := pow2_pos (n - 1)
    omega
termination_by n.toNat

open Classical in
/-- The types whose kinds say that they have values in any program (`inhKind`) have some. -/
theorem pure_inhab (hO : O.Sound) {D : Sorts} {ok : Ty → Prop} {R : Id → Expr → Prop}
    {κ : Kind} : ∀ {T : Ty}, PureTy D ok R [] T → erase T = T → inhKind (pureKind κ T) = true →
      ∃ v, O.WF (.has_type Q (.Env [] []) v T) ∧ O.has_type Q (.Env [] []) v T = true := by
  have prim : ∀ {T : Ty} {v : Value}, Inox.Local.primTy T = true → prim_has_type v T = true →
      ∃ v, O.WF (.has_type Q (.Env [] []) v T) ∧ O.has_type Q (.Env [] []) v T = true := by
    intro T v h hv
    have hw : O.WF (.has_type Q (.Env [] []) v T) := by
      cases T <;> simp [Inox.Local.primTy] at h <;> wf_leaf
    refine ⟨v, hw, ?_⟩
    rw [hO.has_type _ _ _ _ hw]
    cases T <;> simp [Inox.Local.primTy] at h <;> exact hv
  have distinct : ∃ fuel : Int, distinct_values O Q fuel [] = .Ok true :=
    ⟨0, by simp [distinct_values]⟩
  intro T h
  generalize hB : ([] : List Id) = B at h
  induction h with
  | int => exact fun _ _ => prim (v := .IntV 0) rfl rfl
  | bool => exact fun _ _ => prim (v := .BoolV true) rfl rfl
  | prim h =>
    intro _ _
    cases h with
    | unit => exact prim (v := .UnitV) rfl rfl
    | char => exact prim (v := .CharV 0) rfl rfl
    | real => exact prim (v := .RealV 0 1) rfl (by simp [prim_has_type, abs, gcd])
    | string => exact prim (v := .StringV []) rfl (by simp [prim_has_type, valid_chars])
    | bv s w => exact prim (v := .BVV s w 0) rfl (by simp [prim_has_type, pow2_pos w])
    | fp e s =>
      exact prim (v := .FPV e s 0) rfl (by
        simp [prim_has_type, pow2_pos (e + s), fp_canonical, fp_nan, fp_frac])
    | rm => exact prim (v := .RoundingModeV .RNE) rfl rfl
  | @tuple ts ht ih =>
    intro he hi
    simp only [erase, Ty.TupleType.injEq] at he
    simp only [pureKind, inhKind] at hi
    clear ht
    induction ts with
    | nil =>
      have w0 : O.WF (.have_types Q (.Env [] []) [] []) := by wf_leaf
      have w1 : O.WF (.has_type Q (.Env [] []) (.TupleV []) (.TupleType [])) := by wf_of [w0]
      refine ⟨.TupleV [], w1, ?_⟩
      rw [hO.has_type _ _ _ _ w1]
      simp only
      rw [hO.have_types _ _ _ _ w0]
    | cons t ts iht =>
      simp only [erase_all, List.cons.injEq, pureKinds, inhKinds, Bool.and_eq_true] at he hi
      obtain ⟨v, w1, h1⟩ := ih t (by simp) he.1 hi.1
      obtain ⟨vt, w2, h2⟩ := iht (fun t h => ih t (by simp [h])) he.2 hi.2
      cases vt with
      | TupleV vs =>
        obtain ⟨w, e⟩ := tuple_typed hO w1 w2
        exact ⟨.TupleV (v :: vs), w, by rw [e, h1, h2]; rfl⟩
      | _ => rw [hO.has_type _ _ _ _ w2] at h2; simp at h2
  | tparam h => subst hB; cases h
  | refine _ _ _ _ => intro he; exact absurd he (erase_ne_refine _)
  | @set t _ _ _ =>
    intro _ _
    have w0 : O.WF (.all_have_type Q (.Env [] []) [] t) := by wf_leaf
    have w1 : O.WF (.has_type Q (.Env [] []) (.SetV (O.resolve [] t) []) (.SetType t)) := by
      wf_of [w0]
    refine ⟨_, w1, ?_⟩
    rw [hO.has_type _ _ _ _ w1]
    simp only [env_types, decide_true, Bool.true_and]
    rw [hO.all_have_type _ _ _ _ w0]
    simpa using distinct
  | @map k t _ _ _ _ _ ih =>
    intro he hi
    simp only [erase, Ty.MapType.injEq] at he
    simp only [pureKind, inhKind] at hi
    obtain ⟨d, wd, hd⟩ := ih he.2 hi
    have w0 : O.WF (.map_has_type Q (.Env [] []) [] k t) := by wf_leaf
    have w1 : O.WF (.has_type Q (.Env [] [])
        (.MapV (O.resolve [] k) (O.resolve [] t) [] d) (.MapType k t)) := by
      wf_of [wd, w0]
    refine ⟨_, w1, ?_⟩
    rw [hO.has_type _ _ _ _ w1]
    simp only [env_types, decide_true, Bool.true_and, hd]
    rw [hO.map_has_type _ _ _ _ _ w0]
    obtain ⟨f, h⟩ := distinct
    exact decide_eq_true ⟨f, decide_eq_true h⟩
  | adt _ _ _ _ _ => intro _ hi; simp [pureKind, inhKind] at hi
  | sigma _ _ _ => intro he; simp [erase] at he

/-- The values of a type `T` of elements `ElemOf` in both programs. -/
structure ClosedAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (T : Ty) (k : Kind) :
    Prop where
  tyS : Fixed O Ps T
  tyP : Fixed O P (encTy N T)
  alike : TypedAlike O Ps P N R E T0 Ko S [] [] T (encTy N T) k

theorem Fixed.elemTy (hO : O.Sound) {T : Ty} (h : Fixed O Q T) (he : erase T = T) : ElemTy O Q T :=
  ⟨he, Inox.Bridge.resolve_empty hO T, fun _ vars _ v hr => h.wf hr vars v,
    fun _ vars _ v hr => h.same hO hr vars v⟩

theorem ElemTy.fixed (hO : O.Sound) {T : Ty} (h : ElemTy O Q T) : Fixed O Q T :=
  fun tenv vars T v hr => h.same tenv vars T v hr ▸ hO.det_answer (h.wf tenv vars T v hr)

/-- The values of a type parameter, which are integers. -/
theorem tparam_alike (hO : O.Sound) {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool}
    (a : Id) : ClosedAlike O Ps P N R E T0 Ko S (.TypeParameter a) .int := by
  have hw : ∀ (Q : Program) vars v, O.WF (.has_type Q (.Env [] vars) v (.TypeParameter a)) :=
    fun Q vars v => by wf_leaf
  have int : ∀ (Q : Program) vars v, O.has_type Q (.Env [] vars) v (.TypeParameter a) = true ↔
      ∃ n, v = .IntV n := fun Q vars v => by
    rw [hO.has_type _ _ _ _ (hw Q vars v)]
    simp only [env_types, lookup_type]
    cases v <;> simp
  have ty : ∀ Q : Program, ElemTy O Q (.TypeParameter a) := fun Q =>
    elemTy_of_plain hO (plainSorts_none Q) rfl rfl (hw Q [])
  refine ⟨(ty Ps).fixed hO, (ty P).fixed hO, hw Ps, hw P, fun vars vars' v hv => ?_,
    fun vars vars' v hv => ?_⟩
  · obtain ⟨n, rfl⟩ := (int Ps vars v).1 hv
    exact ⟨_, (int P vars' _).2 ⟨n, rfl⟩, .int n⟩
  · obtain ⟨n, rfl⟩ := (int P vars' v).1 hv
    exact ⟨_, (int Ps vars _).2 ⟨n, rfl⟩, .int n⟩

open Inox.Local in
/-- The values of a type of elements that quantifiers may range over relate to those of its encoding,
where those of the kind `κ i` relate as elements `i`. -/
theorem elemOf_alike {R : Nat → Value → Value → Prop} {E : Nat → Value → Value → Bool}
    (hB : BaseCore O Ps P N R E T0 Ko S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {oks : Id → Bool} (hoS : PlainSorts Ps oks)
    (hoP : PlainSorts P oks) {κ : Nat → Kind}
    (hκ : ∀ i v v', Rel O P N R E T0 Ko S (κ i) v v' → R i v v') {T : Ty} {k : Kind}
    (h : ElemOf S N oks T0 κ T k) :
    erase T = T → noBag N T = true → ClosedAlike O Ps P N R E T0 Ko S T k := by
  have hO := hB.sound
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  have wS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo hB.sortsS)
  have wP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo hB.sortsP)
  have enc : ∀ {A : Ty}, erase A = A → noBag N A = true →
      erase (O.resolve [] (encTy N A)) = encTy N (erase (O.resolve [] A)) ∧
        noBag N (erase (O.resolve [] A)) = true := fun he hn => by
    rw [res, res, erase_enc, he]; exact ⟨rfl, hn⟩
  -- the values of `T0 i` are elements `i`
  have elem : ∀ {i}, ClosedAlike O Ps P N R E T0 Ko S (T0 i) (κ i) →
      ClosedAlike O Ps P N R E T0 Ko S (T0 i) (.elem i) := fun {i} h =>
    ⟨h.tyS, h.tyP, h.alike.wfS, h.alike.wfP,
      fun vars vars' v hv => let ⟨v', h1, h2⟩ := h.alike.fwd vars vars' v hv
        ⟨v', h1, .elem i _ _ (hκ i _ _ h2)⟩,
      fun vars vars' v hv => let ⟨v', h1, h2⟩ := h.alike.back vars vars' v hv
        ⟨v', h1, .elem i _ _ (hκ i _ _ h2)⟩⟩
  induction h with
  | tparam a => exact fun _ _ => tparam_alike hO a
  | @pure T h hb hp =>
    intro he _
    have wf : ∀ {Q : Program}, SortsIn S.sorts S.invs Q → Inox.CallPred.Defines S.calls Q →
        ∀ vars v, O.WF (.has_type Q (.Env [] vars) v T) := fun {Q} sQ dQ vars v =>
      pure_wf hO sQ hSo.1 (Inox.CallPred.pred_wf (O := O) dQ (invCalls hSo sQ)) (n := 0)
        (tenv' := []) vars h (by simp [Cond]) v
    have same : ∀ vars vars' v, O.has_type Ps (.Env [] vars) v T = O.has_type P (.Env [] vars') v T :=
      fun vars vars' v => has_type_same hO hB.sortsS hB.sortsP hSo.1 wS wP
        (Inox.CallPred.pred_same hO hC hB.sortsS hB.sortsP (invCalls hSo hB.sortsS))
        (sizeOf v) v (Nat.le_refl _) 0 vars vars' h (by simp [Cond])
    have rel : ∀ vars v, O.has_type Ps (.Env [] vars) v T = true →
        Rel O P N R E T0 Ko S (pureKind S.paramKind T) v v := fun vars v hv =>
      rel_pure hO hSo hB.sortsS wS (sizeOf v) v (Nat.le_refl _) 0 vars h (by simp [Cond]) hv
    have w := wf hB.sortsS hC.1
    have w' := wf hB.sortsP hC.2
    have f := (elemTy_of_plain hO hoS he hp (w [])).fixed hO
    have f' := (elemTy_of_plain hO hoP he hp (w' [])).fixed hO
    refine ⟨f, hb.symm ▸ f', ?_⟩
    rw [hb]
    exact ⟨w, w', fun vars vars' v hv => ⟨v, (same vars vars' v) ▸ hv, rel vars v hv⟩,
      fun vars vars' v hv => have hv := (same vars vars' v).trans hv; ⟨v, hv, rel vars v hv⟩⟩
  | elem _ _ ih => exact fun he hn => elem (ih he hn)
  | @bag i _ ih =>
    intro _ _
    have h := elem (ih (hB.erased i) (hB.noBag i))
    exact ⟨fixed_bag hO h.tyS, by
      simpa only [encTy] using fixed_wrap hO hB.typing hB.names hB.bags hB.sort hB.onlyTrees hB.wrap
        hB.onlyWrap h.tyP, by
      simpa only [encTy] using bag_alike hB h.alike (.inl rfl) (by rw [res, hB.erased]) (by
        simp only [Inox.Bridge.resolve_all_empty hO, erase_all, erase_enc, hB.erased])⟩
  | set _ hk ih =>
    intro he hn
    simp only [erase, Ty.SetType.injEq] at he
    simp only [noBag] at hn
    have h := ih he hn
    exact ⟨fixed_set hO h.tyS, by simpa only [encTy] using fixed_set hO h.tyP, by
      simpa only [encTy] using set_alike hB h.alike hk (enc he hn)⟩
  | map _ _ hk ihk ihv =>
    intro he hn
    simp only [erase, Ty.MapType.injEq] at he
    simp only [noBag, Bool.and_eq_true] at hn
    have h := ihk he.1 hn.1
    have h' := ihv he.2 hn.2
    exact ⟨fixed_map hO h.tyS h'.tyS, by simpa only [encTy] using fixed_map hO h.tyP h'.tyP, by
      simpa only [encTy] using
        map_alike hB h.alike h'.alike hk (enc he.1 hn.1) (enc he.2 hn.2)⟩
  | tupleNil =>
    intro _ _
    have e : encTy N (.TupleType []) = .TupleType [] := by simp only [encTy, encTys]
    exact ⟨fixed_tuple_nil hO, e ▸ fixed_tuple_nil hO, e.symm ▸ nil_alike hO⟩
  | tupleCons _ _ ih ihr =>
    intro he hn
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    simp only [noBag, noBags, Bool.and_eq_true] at hn
    have h := ih he.1 hn.1
    have h' := ihr (by simp only [erase, he.2]) (by simp only [noBag, hn.2])
    have hP := h'.tyP
    have hA := h'.alike
    simp only [encTy] at hP hA
    exact ⟨fixed_tuple_cons hO h.tyS h'.tyS, by
      simpa only [encTy, encTys] using fixed_tuple_cons hO h.tyP hP, by
      simpa only [encTy, encTys] using cons_alike hO h.alike hA⟩

/-- A type of elements that quantifiers may range over has values, unless its kind says that it may
have none. -/
theorem elemOf_inhab (hO : O.Sound) {oks : Id → Bool} {κ : Nat → Kind}
    (hf : ∀ {T k}, ElemOf S N oks T0 κ T k → erase T = T → noBag N T = true → Fixed O Ps T)
    (he0 : ∀ i, erase (T0 i) = T0 i) (hn0 : ∀ i, noBag N (T0 i) = true) {T : Ty} {k : Kind}
    (h : ElemOf S N oks T0 κ T k) : erase T = T → noBag N T = true → inhKind k = true →
      ∃ v, O.has_type Ps (.Env [] []) v T = true := by
  have res : ∀ T, O.resolve [] T = T := Inox.Bridge.resolve_empty hO
  induction h with
  | tparam a => exact fun _ _ _ => ⟨.IntV 0, by rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl⟩
  | pure h _ _ =>
    intro he _ hk
    obtain ⟨v, _, hv⟩ := pure_inhab (Q := Ps) hO h he hk
    exact ⟨v, hv⟩
  | elem _ hi ih => exact fun he hn _ => ih he hn hi
  | @bag i h _ =>
    intro _ _ _
    exact ⟨.BagV (T0 i) [], (bag_iff hO ((hf h (he0 i) (hn0 i)).nil_wf hO [])).2
      ⟨_, _, rfl, by rw [env_types, res], by simp, 0, by simp [bag_elems, distinct_values]⟩⟩
  | @set A k h _ _ =>
    intro he hn _
    simp only [erase, Ty.SetType.injEq] at he
    simp only [noBag] at hn
    exact ⟨.SetV A [], (Inox.SetOps.set_iff hO ((hf h he hn).nil_wf hO [])).2
      ⟨_, _, rfl, by rw [env_types, res], by simp, 0, by simp [distinct_values]⟩⟩
  | @map A B kk kv h h' _ _ ih =>
    intro he hn hk
    simp only [erase, Ty.MapType.injEq] at he
    simp only [noBag, Bool.and_eq_true] at hn
    simp only [inhKind] at hk
    obtain ⟨d, hd⟩ := ih he.2 hn.2 hk
    exact ⟨.MapV A B [] d, (Inox.SetOps.map_iff hO ((hf h he.1 hn.1).nil_wf hO [])
      ((hf h' he.2 hn.2).nil_wf hO [])).2 ⟨_, _, _, _, rfl, by rw [env_types, res],
        by rw [env_types, res], hd, by simp, 0, by simp [map_keys, distinct_values]⟩⟩
  | tupleNil =>
    exact fun _ _ _ => ⟨.TupleV [], by
      rw [hO.has_type _ _ _ _ ((fixed_tuple_nil hO).nil_wf hO [] _)]
      dsimp only
      rw [hO.have_types _ _ _ _ (by wf_leaf)]⟩
  | @tupleCons t ts k ks h hr ih ihr =>
    intro he hn hk
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at he
    simp only [noBag, noBags, Bool.and_eq_true] at hn
    simp only [inhKind, inhKinds, Bool.and_eq_true] at hk
    have he' : erase (.TupleType ts) = .TupleType ts := by simp only [erase, he.2]
    have hn' : noBag N (.TupleType ts) = true := by simp only [noBag, hn.2]
    obtain ⟨v, hv⟩ := ih he.1 hn.1 hk.1
    obtain ⟨vs, hvs⟩ := ihr he' hn' (by simp only [inhKind, hk.2])
    have w := (hf hr he' hn').nil_wf hO []
    obtain ⟨vs, rfl⟩ : ∃ us, vs = .TupleV us := by
      rw [hO.has_type _ _ _ _ (w _)] at hvs
      cases vs <;> simp only [Bool.false_eq_true] at hvs
      exact ⟨_, rfl⟩
    exact ⟨.TupleV (v :: vs), by
      rw [(tuple_typed hO ((hf h he.1 hn.1).nil_wf hO [] v) (w _)).2, hv, hvs]; rfl⟩

open Inox.Local in
/-- The hypotheses of `Base` on the elements of bags can be met, given those on the definitions of
the programs. The elements `i` are of the kind `κ i`, without functions. -/
theorem base_exists (hO : O.Sound) (hT : O.TypingWF P) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) (hot : OnlyTrees N P) (how : OnlyWrap N P)
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P)
    (hKo : KeyEq O Ps Ko (veq O Ps)) (hKoC : ∀ v, Ko v → has_closure v = false)
    (other : ∀ a b, Ko a → Ko b → ∀ fuel fuel', O.value_eq Ps fuel a b = O.value_eq P fuel' a b)
    (cS : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs Ps)
    (cP : ∀ c s fs, S.ctors c = some (s, fs) → CtorIn c s fs P)
    (pS : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn c s fs Ps)
    (pP : ∀ c s fs, S.pctors c = some (s, fs) → CtorIn c s fs P)
    (hm : ∀ f g, S.merge = some (f, g) → MergeIn f g P)
    (hE : S.extEq = false → ∃ fns cs ss is ft, Ps = .Program fns cs ss is .NoFunctionEquality ft)
    (sS : SortsIn S.sorts S.invs Ps) (sP : SortsIn S.sorts S.invs P)
    {κ : Nat → Kind} (hκ : ∀ i, S.elemKind i = .elem i ∨ S.elemKind i = κ i)
    {A : Id → Bool} (hA : S.fo A) (hfo : ∀ i, foKind A (κ i) = true)
    (hf : ∀ i, S.flatElem i = true → Nb S (κ i))
    (erased : ∀ i, erase (T0 i) = T0 i) (noBag : ∀ i, noBag N (T0 i) = true)
    {oks : Id → Bool} (hoS : PlainSorts Ps oks) (hoP : PlainSorts P oks)
    (hq : ∀ i, S.quant i = true → ElemOf S N oks T0 κ (T0 i) (κ i) ∧
      (S.elemKind i = .elem i → inhKind (κ i) = true)) :
    Base O Ps P N (elems O Ps P N T0 Ko S κ) (fun _ => veq O Ps) T0 Ko S inv bi eq b1 b2 := by
  have wS := Inox.CallPred.pred_wf (O := O) hC.1 (invCalls hSo sS)
  have wP := Inox.CallPred.pred_wf (O := O) hC.2 (invCalls hSo sP)
  have ok := stage_ok (T0 := T0) hO hN hP hW hQ h12 hKo other cS cP pS pP hE hA hfo hf
  have up : ∀ n m i v v', n ≤ m → stage O Ps P N T0 Ko S κ n i v v' →
      stage O Ps P N T0 Ko S κ m i v v' := by
    intro n m i v v' h
    induction h with
    | refl => exact id
    | step _ ih => exact fun h => (ok _).2 i v v' (ih h)
  have noClosure : ∀ n i v v', stage O Ps P N T0 Ko S κ n i v v' →
      has_closure v = false ∧ has_closure v' = false := by
    intro n
    induction n with
    | zero => exact fun _ _ _ h => h.elim
    | succ n ih => exact fun i v v' h => rel_noClosure hA ih hKoC h (hfo i)
  -- facts about finitely many elements hold where they hold at each stage
  have two : ∀ {i a a' b b'}, elems O Ps P N T0 Ko S κ i a a' → elems O Ps P N T0 Ko S κ i b b' →
      ∃ n, stage O Ps P N T0 Ko S κ n i a a' ∧ stage O Ps P N T0 Ko S κ n i b b' :=
    fun ⟨n, h⟩ ⟨m, h'⟩ =>
      ⟨max n m, up _ _ _ _ _ (Nat.le_max_left ..) h, up _ _ _ _ _ (Nat.le_max_right ..) h'⟩
  have keyS : ∀ i, KeyEq O Ps (Dom (elems O Ps P N T0 Ko S κ i)) (veq O Ps) := fun i => {
      eq := fun fuel a b ⟨_, ha⟩ ⟨_, hb⟩ =>
        let ⟨n, h1, h2⟩ := two ha hb; ((ok n).1.keyS i).eq fuel a b ⟨_, h1⟩ ⟨_, h2⟩
      refl := fun a ⟨_, n, h⟩ => ((ok n).1.keyS i).refl a ⟨_, h⟩
      symm := fun a b ⟨_, ha⟩ ⟨_, hb⟩ =>
        let ⟨n, h1, h2⟩ := two ha hb; ((ok n).1.keyS i).symm a b ⟨_, h1⟩ ⟨_, h2⟩
      trans := fun a b c ⟨_, ha⟩ ⟨_, hb⟩ ⟨_, m, hc⟩ =>
        let ⟨n, h1, h2⟩ := two ha hb
        ((ok (max n m)).1.keyS i).trans a b c ⟨_, up _ _ _ _ _ (Nat.le_max_left ..) h1⟩
          ⟨_, up _ _ _ _ _ (Nat.le_max_left ..) h2⟩ ⟨_, up _ _ _ _ _ (Nat.le_max_right ..) hc⟩ }
  have key : ∀ i, KeyRel O P (elems O Ps P N T0 Ko S κ i) (veq O Ps) := fun i => ⟨fun a a' b b' ha hb =>
      let ⟨n, h1, h2⟩ := two ha hb; ((ok n).1.key i).eq a a' b b' h1 h2⟩
  have core : BaseCore O Ps P N (elems O Ps P N T0 Ko S κ) (fun _ => veq O Ps) T0 Ko S inv bi eq b1
      b2 := {
    sound := hO, typing := hT, names := hN, bags := hP, sort := hS, wrap := hW
    onlyTrees := hot, onlyWrap := how, equals := hQ, h12 := h12, other := other
    ctorS := cS, ctor := cP, pctorS := pS, merge := hm, pctor := pP
    erased := erased, noBag := noBag
    noFunEq := hE, sortsS := sS, sortsP := sP
    keyS := keyS, key := key
    keyK := fun k ⟨_, hA', hk⟩ => ⟨_, rel_keyEq hO keyS hKo cS pS hA' hk⟩
    flat := fun i hi a a' b b' ha hb =>
      let ⟨n, h1, h2⟩ := two ha hb; (ok n).1.flat i hi a a' b b' h1 h2
    noClosure := fun i v v' ⟨n, h⟩ => noClosure n i v v' h
    kindR := fun i v v' h => by
      rcases hκ i with e | e
      · rw [e] at h
        cases h with
        | elem _ _ _ h => exact h
      · rw [e] at h
        obtain ⟨n, h⟩ := rel_lower hO hN hP up (fun n => (ok n).1.keyS) (fun n => (ok n).1.key) hA h
          (hfo i)
        exact ⟨n + 1, h⟩
    relK := fun i v v' h => by
      rcases hκ i with e | e
      · exact e ▸ .elem i v v' h
      · obtain ⟨n, h⟩ := h
        cases n with
        | zero => exact h.elim
        | succ n =>
          exact e ▸ rel_lift hO hN hP (fun i v v' h => ⟨n, h⟩) keyS key h }
  have kind : ∀ i v v', Rel O P N (elems O Ps P N T0 Ko S κ) (fun _ => veq O Ps) T0 Ko S (κ i) v v' →
      elems O Ps P N T0 Ko S κ i v v' := fun i v v' h =>
    let ⟨n, h⟩ := rel_lower hO hN hP up (fun n => (ok n).1.keyS) (fun n => (ok n).1.key) hA h (hfo i)
    ⟨n + 1, h⟩
  have alike := fun {T k} h => elemOf_alike core hSo hC hoS hoP kind (T := T) (k := k) h
  exact { core with
    typed := fun i hi =>
      let h := alike (hq i hi).1 (erased i) (noBag i)
      ⟨h.tyS.elemTy hO (erased i), h.tyP.elemTy hO (by rw [erase_enc, erased i]),
        fun v hv => let ⟨v', h1, h2⟩ := h.alike.fwd [] [] v hv; ⟨v', h1, kind i _ _ h2⟩,
        fun v hv => let ⟨v', h1, h2⟩ := h.alike.back [] [] v hv; ⟨v', h1, kind i _ _ h2⟩⟩
    inhab := fun i hi hk => elemOf_inhab hO (fun h he hn => (alike h he hn).tyS) erased noBag
      (hq i hi).1 (erased i) (noBag i) (by
        rcases hκ i with e | e
        · exact (hq i hi).2 e
        · exact e ▸ hk) }

end

end Inox.Encoded
