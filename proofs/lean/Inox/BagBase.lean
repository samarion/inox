/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagStages
import Inox.Compare
import Inox.ArgTyping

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
quantifiers range over (`S.quant`) are type parameters and types without bags (`ElemOf`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing

section
variable {O : Oracle} {Ps P Q : Program} {N : Names} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
  {inv bi eq b1 b2 : Id}

open Inox.Local in
/-- A type `T0` of elements that quantifiers may range over, with the kind of its values: a type
parameter, whose values are integers, or a type without refinements nor bags whose sorts with type
arguments are of `oks`. -/
inductive ElemOf (S : Sig) (N : Names) (oks : Id → Bool) : Ty → Kind → Prop where
  | tparam (a : Id) : ElemOf S N oks (.TypeParameter a) .int
  | pure {T : Ty} (h : PureTy S.sorts S.ok (Inox.CallPred.Pred S.calls) [] T)
      (hb : encTy N T = T) (hp : plainTy oks (fun _ => true) T = true) :
      ElemOf S N oks T (pureKind S.paramKind T)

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

open Inox.Local in
/-- The hypotheses of `Base` on the elements of bags can be met, given those on the definitions of
the programs. The elements `i` are of the kind `κ i`, without functions. -/
theorem base_exists (hO : O.Sound) (hT : O.TypingWF P) (hN : N.Distinct) (hP : HasBags N P)
    (hS : HasSort N inv bi P) (hW : HasWrap N eq P) (hot : OnlyTrees N P) (how : OnlyWrap N P)
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P)
    (hKo : KeyEq O Ps Ko (veq O Ps)) (hKoC : ∀ v, Ko v → has_closure v = false)
    (other : ∀ a b, Ko a → Ko b → ∀ fuel fuel', O.value_eq Ps fuel a b = O.value_eq P fuel' a b)
    (extO : ∀ a b, Ko a → Ko b → SameExt O Ps P a a b b)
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
    (hfe : (∃ ks, S.cmpArgs ks = true) → (ComparesFns Ps ↔ ComparesFns P))
    (closed : ∀ i, O.resolve [] (T0 i) = T0 i)
    (erased : ∀ i, erase (T0 i) = T0 i) (noBag : ∀ i, noBag N (T0 i) = true)
    {oks : Id → Bool} (hoS : PlainSorts Ps oks) (hoP : PlainSorts P oks)
    (hq : ∀ i, S.quant i = true → ElemOf S N oks (T0 i) (κ i) ∧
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
  have same : ∀ n i a a' b b', stage O Ps P N T0 Ko S κ n i a a' → stage O Ps P N T0 Ko S κ n i b b' →
      SameExt O Ps P a a' b b' := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ h => h.elim
    | succ n ih => exact fun i _ _ _ _ h h' => fo_sameExt (ok n).1 ih extO hA (hfo i) h h'
  -- facts about finitely many elements hold where they hold at each stage
  have two : ∀ {i a a' b b'}, elems O Ps P N T0 Ko S κ i a a' → elems O Ps P N T0 Ko S κ i b b' →
      ∃ n, stage O Ps P N T0 Ko S κ n i a a' ∧ stage O Ps P N T0 Ko S κ n i b b' :=
    fun ⟨n, h⟩ ⟨m, h'⟩ =>
      ⟨max n m, up _ _ _ _ _ (Nat.le_max_left ..) h, up _ _ _ _ _ (Nat.le_max_right ..) h'⟩
  have typed : ∀ i, S.quant i = true →
      ElemAlike O Ps P N (elems O Ps P N T0 Ko S κ i) (T0 i) := by
    intro i hi
    have hT0 := (hq i hi).1
    have he := erased i
    generalize hk : κ i = k at hT0
    generalize T0 i = T at hT0 he
    cases hT0 with
    | tparam a =>
      have ty : ∀ Q : Program, ElemTy O Q (.TypeParameter a) := fun Q => by
        have hw : ∀ v, O.WF (.has_type Q (.Env [] []) v (.TypeParameter a)) := fun v => by wf_leaf
        exact elemTy_of_plain hO (plainSorts_none Q) rfl rfl hw
      have int : ∀ (Q : Program) v, O.has_type Q (.Env [] []) v (.TypeParameter a) = true →
          ∃ n, v = .IntV n := fun Q v hv => by
        rw [hO.has_type _ _ _ _ (by wf_leaf)] at hv
        simp only [env_types, lookup_type] at hv
        cases v <;> simp at hv
        exact ⟨_, rfl⟩
      have typ : ∀ (Q : Program) n, O.has_type Q (.Env [] []) (.IntV n) (.TypeParameter a) =
          O.has_type P (.Env [] []) (.IntV n) (.TypeParameter a) := fun Q n => by
        rw [hO.has_type _ _ _ _ (by wf_leaf), hO.has_type _ _ _ _ (by wf_leaf)]
        simp [env_types, lookup_type]
      have rel : ∀ n, elems O Ps P N T0 Ko S κ i (.IntV n) (.IntV n) := fun n =>
        ⟨1, by simp only [stage, hk]; exact .int n⟩
      refine ⟨ty Ps, ty P, fun v hv => ?_, fun v hv => ?_⟩
      · obtain ⟨n, rfl⟩ := int Ps v hv
        exact ⟨_, typ Ps n ▸ hv, rel n⟩
      · obtain ⟨n, rfl⟩ := int P v hv
        exact ⟨_, (typ Ps n).trans hv, rel n⟩
    | pure h hb hp =>
      have wf : ∀ {Q : Program}, SortsIn S.sorts S.invs Q → Inox.CallPred.Defines S.calls Q →
          ∀ v, O.WF (.has_type Q (.Env [] []) v T) := fun {Q} sQ dQ v =>
        pure_wf hO sQ hSo.1 (Inox.CallPred.pred_wf (O := O) dQ (invCalls hSo sQ)) (n := 0)
          (tenv' := []) [] h (by simp [Cond]) v
      have same : ∀ v, O.has_type Ps (.Env [] []) v T = O.has_type P (.Env [] []) v T := fun v =>
        has_type_same hO sS sP hSo.1 wS wP
          (Inox.CallPred.pred_same hO hC sS sP (invCalls hSo sS))
          (sizeOf v) v (Nat.le_refl _) 0 [] [] h (by simp [Cond])
      have rel : ∀ v, O.has_type P (.Env [] []) v T = true → elems O Ps P N T0 Ko S κ i v v :=
        fun v hv => ⟨1, by
          simp only [stage, hk]
          exact rel_pure hO hSo sP wP (sizeOf v) v (Nat.le_refl _) 0 [] h (by simp [Cond]) hv⟩
      refine ⟨elemTy_of_plain hO hoS he hp (wf sS hC.1), ?_, fun v hv => ?_, fun v hv => ?_⟩
      · rw [hb]; exact elemTy_of_plain hO hoP he hp (wf sP hC.2)
      · rw [hb]; rw [same] at hv; exact ⟨v, hv, rel v hv⟩
      · rw [hb] at hv; exact ⟨v, (same v).trans hv, rel v hv⟩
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
  exact {
    sound := hO, typing := hT, names := hN, bags := hP, sort := hS, wrap := hW
    onlyTrees := hot, onlyWrap := how, equals := hQ, h12 := h12, other := other
    ctorS := cS, ctor := cP, pctorS := pS, merge := hm, pctor := pP
    erased := erased, noBag := noBag, typed := typed
    closed := closed, extO := extO, funEq := hfe
    ext := fun i a a' b b' ha hb => let ⟨n, h1, h2⟩ := two ha hb; same n i a a' b b' h1 h2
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
          exact e ▸ rel_lift hO hN hP (fun i v v' h => ⟨n, h⟩) keyS key h
    inhab := fun i hi hk => by
      obtain ⟨hT0, h0⟩ := hq i hi
      have hk' : inhKind (κ i) = true := by
        rcases hκ i with e | e
        · exact h0 e
        · exact e ▸ hk
      have he := erased i
      generalize κ i = k at hT0 hk'
      generalize T0 i = T at hT0 he
      cases hT0 with
      | tparam a => exact ⟨.IntV 0, by rw [hO.has_type _ _ _ _ (by wf_leaf)]; rfl⟩
      | pure h _ _ =>
        obtain ⟨v, _, hv⟩ := pure_inhab (Q := Ps) hO h he hk'
        exact ⟨v, hv⟩ }

end

end Inox.Encoded
