module

-- SPDX-License-Identifier: Apache-2.0
public import Inox.BagInput.Fit
public import Inox.Refined
public import Inox.EncodesMove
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
# The elements of bags of the encoder of a coverage

`fit_of` describes the program in `sigOf C`, the signature of the coverage `C` with the elements of
every other type past those of the coverage. This file gives what `Coverage.encoded` assumes of the
elements of bags (`Base`) in that signature, from what the checks of the coverage give in the
signature of the coverage. The two signatures differ only in the kinds of the elements past those
of the coverage, which the coverage reads as elements (`.elem i`), and in the functions. What the
checks give at kinds that mention only the elements of the coverage (`kindBelow`) carries over.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-! ## Kinds that mention only the first elements -/

mutual
/-- The kind mentions only the elements below `n`. -/
def kindBelow (n : Nat) : Kind → Bool
  | .elem i => decide (i < n)
  | .bag i => decide (i < n)
  | .tuple ks => kindsBelow n ks
  | .fn ks k => kindsBelow n ks && kindBelow n k
  | .set k => kindBelow n k
  | .app _ ks => kindsBelow n ks
  | .map k v => kindBelow n k && kindBelow n v
  | _ => true
def kindsBelow (n : Nat) : List Kind → Bool
  | [] => true
  | k :: ks => kindBelow n k && kindsBelow n ks
end

theorem kindsBelow_getElem? {n : Nat} : ∀ {ks : List Kind}, kindsBelow n ks = true → ∀ (i : Nat),
    kindBelow n ((ks[i]?).getD .int) = true
  | [], _, i => by simp [kindBelow]
  | k :: ks, h, i => by
    simp only [kindsBelow, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using kindsBelow_getElem? h.2 i

mutual
theorem kindBelow_subst {n : Nat} {ks : List Kind} (hks : kindsBelow n ks = true) :
    ∀ k, kindBelow n k = true → kindBelow n (substKind ks k) = true
  | .param i, _ => by simpa only [substKind] using kindsBelow_getElem? hks i
  | .tuple ls, h => by
    simp only [kindBelow, substKind] at h ⊢; exact kindsBelow_subst hks ls h
  | .fn ls l, h => by
    simp only [kindBelow, substKind, Bool.and_eq_true] at h ⊢
    exact ⟨kindsBelow_subst hks ls h.1, kindBelow_subst hks l h.2⟩
  | .set l, h => by
    simp only [kindBelow, substKind] at h ⊢; exact kindBelow_subst hks l h
  | .app s ls, h => by
    simp only [kindBelow, substKind] at h ⊢; exact kindsBelow_subst hks ls h
  | .map k v, h => by
    simp only [kindBelow, substKind, Bool.and_eq_true] at h ⊢
    exact ⟨kindBelow_subst hks k h.1, kindBelow_subst hks v h.2⟩
  | .elem _, h | .int, h | .bool, h | .bag _, h | .adt _, h | .prim _, h | .other _, h
  | .prop, h => by simpa only [substKind] using h
theorem kindsBelow_subst {n : Nat} {ks : List Kind} (hks : kindsBelow n ks = true) :
    ∀ ls, kindsBelow n ls = true → kindsBelow n (substKinds ks ls) = true
  | [], _ => rfl
  | l :: ls, h => by
    simp only [kindsBelow, substKinds, Bool.and_eq_true] at h ⊢
    exact ⟨kindBelow_subst hks l h.1, kindsBelow_subst hks ls h.2⟩
end

theorem kindsBelow_map {n : Nat} (f : Kind → Kind) :
    ∀ {fs : List (Id × Kind)}, kindsBelow n (fs.map Prod.snd) = true →
      (∀ k, kindBelow n k = true → kindBelow n (f k) = true) →
      kindsBelow n ((fs.map fun p => (p.1, f p.2)).map Prod.snd) = true
  | [], _, _ => rfl
  | p :: fs, h, hf => by
    simp only [List.map_cons, kindsBelow, Bool.and_eq_true] at h ⊢
    exact ⟨hf _ h.1, kindsBelow_map f h.2 hf⟩

/-! ## Moving to a signature with more elements -/

section Move
variable {S : Sig} {ek : Nat → Kind} {fa : Id → List Ty → Option (List Kind × Kind)}
  {ta : Id → List Ty → Bool} {qt : Nat → Bool}
  {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}

/-- The types of elements of `ElemOf` at kinds below `n` carry over to a signature with other
elements, where the elements below `n` are the same. -/
theorem elemOf_move {N : Names} {oks : Id → Bool} {F : Id → List Ty → Kind → Prop}
    {T0 T0' : Nat → Ty} {κ κ' : Nat → Kind} {n : Nat}
    (hT : ∀ i, i < n → T0' i = T0 i) (hκ : ∀ i, i < n → κ' i = κ i)
    (hb : ∀ i, i < n → kindBelow n (κ i) = true) {T : Ty} {k : Kind}
    (h : ElemOf S N oks F T0 κ T k) : kindBelow n k = true →
      ElemOf (S.withElems ek fa ta qt fu fl tot) N oks F T0' κ' T k := by
  induction h with
  | tparam a => exact fun _ => .tparam a
  | pure h hb' hp => exact fun _ => .pure h hb' hp
  | sort h => exact fun _ => .sort h
  | @elem i _ hi ih =>
    intro hk
    have hi' : i < n := by simpa [kindBelow] using hk
    have := ElemOf.elem (S := S.withElems ek fa ta qt fu fl tot) (N := N) (oks := oks) (F := F) (T0 := T0') (κ := κ')
      (i := i) (by rw [hT i hi', hκ i hi']; exact ih (hb i hi')) (by rw [hκ i hi']; exact hi)
    rwa [hT i hi'] at this
  | @bag i _ ih =>
    intro hk
    have hi' : i < n := by simpa [kindBelow] using hk
    have := ElemOf.bag (S := S.withElems ek fa ta qt fu fl tot) (N := N) (oks := oks) (F := F) (T0 := T0') (κ := κ')
      (i := i) (by rw [hT i hi', hκ i hi']; exact ih (hb i hi'))
    rwa [hT i hi'] at this
  | set _ hk ih =>
    intro hb'
    simp only [kindBelow] at hb'
    exact .set (ih hb') hk
  | map _ _ hk ih ih' =>
    intro hb'
    simp only [kindBelow, Bool.and_eq_true] at hb'
    exact .map (ih hb'.1) (ih' hb'.2) hk
  | tupleNil => exact fun _ => .tupleNil
  | tupleCons _ _ ih ihr =>
    intro hb'
    simp only [kindBelow, kindsBelow, Bool.and_eq_true] at hb'
    exact .tupleCons (ih hb'.1) (ihr (by simpa only [kindBelow] using hb'.2))

theorem fieldsEnc_move {N : Names} {pred : Kind → Id → Expr → Expr → Prop}
    {field field' : Ty → Kind → Prop} {tps : List Id} {args : List Ty} {n : Nat}
    (hf : ∀ T k, kindBelow n k = true → field T k → field' T k) :
    ∀ {ps ps' : List Param} {ks : List Kind}, FieldsEnc N pred field tps args ps ps' ks →
      kindsBelow n ks = true → FieldsEnc N pred field' tps args ps ps' ks := by
  intro ps ps' ks h
  induction h with
  | nil => exact fun _ => .nil
  | cons h hfd _ ih =>
    intro hb
    simp only [kindsBelow, Bool.and_eq_true] at hb
    exact .cons h (hf _ _ hb.1 hfd) (ih hb.2)

/-- The encodings of the sorts of `F` carry over to a signature with other elements, where the
kinds of `F` and those of the fields of constructors mention only the elements below `n`, which
are the same. -/
theorem sortsOf_move {Ps P : Program} {N : Names} {oks : Id → Bool}
    {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {F : Id → List Ty → Kind → Prop}
    {T0 T0' : Nat → Ty} {κ κ' : Nat → Kind} {n : Nat}
    (hT : ∀ i, i < n → T0' i = T0 i) (hκ : ∀ i, i < n → κ' i = κ i)
    (hb : ∀ i, i < n → kindBelow n (κ i) = true)
    (hF : ∀ s args k, F s args k → kindBelow n k = true)
    (hc : ∀ c s fs, S.ctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (hpc : ∀ c s fs, S.pctors c = some (s, fs) → kindsBelow n (fs.map Prod.snd) = true)
    (h : SortsOf Ps P S N oks pred F T0 κ) : SortsOf Ps P (S.withElems ek fa ta qt fu fl tot) N oks pred F T0' κ' := by
  intro s args k hFk
  obtain ⟨he, hp, tps, hs⟩ := h s args k hFk
  refine ⟨he, hp, tps, ⟨hs.len, hs.noBag, hs.kind, hs.sortS, hs.sortP, fun c ps hd => ?_, hs.ctorP⟩⟩
  obtain ⟨ps', ks, hd', hck, hfe⟩ := hs.ctorS c ps hd
  refine ⟨ps', ks, hd', hck, fieldsEnc_move (fun T k hk hf => ⟨elemOf_move hT hκ hb hf.1 hk, hf.2⟩)
    hfe ?_⟩
  rcases hck with ⟨_, rfl, fs, hfs, rfl⟩ | ⟨fs, κs, rfl, hfs, rfl⟩
  · exact hc _ _ _ hfs
  · have hk := hF s args _ hFk
    simp only [kindBelow] at hk
    exact kindsBelow_map (substKind κs) (hpc _ _ _ hfs) (kindBelow_subst hk)


/-- What `BaseCore` assumes in a signature with other elements gives it in `S`, where the kinds of
the elements of `S` are either the elements themselves or those of the other signature, without
functions. -/
theorem BaseCore.restrict {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {inv bi eq b1 b2 : Id}
    {A : Id → Bool} (hA : S.fo A)
    (hE : ∀ i, S.elemKind i = .elem i ∨ (ek i = S.elemKind i ∧ foKind A (S.elemKind i) = true))
    (h : BaseCore O Ps P N R E T0 (S.withElems ek fa ta qt fu fl tot) inv bi eq b1 b2) :
    BaseCore O Ps P N R E T0 S inv bi eq b1 b2 :=
  { h with
    kindR := fun i v v' hr => by
      rcases hE i with he | ⟨he, hk⟩
      · rw [he] at hr; cases hr; assumption
      · refine h.kindR i v v' ?_
        show Rel O P N R E T0 (S.withElems ek fa ta qt fu fl tot) (ek i) v v'
        rw [he]; exact rel_ctors (S := S) (S' := S.withElems ek fa ta qt fu fl tot) rfl rfl hA hr hk
    relK := fun i v v' hr => by
      rcases hE i with he | ⟨he, hk⟩
      · rw [he]; exact .elem i v v' hr
      · have := h.relK i v v' hr
        change Rel O P N R E T0 (S.withElems ek fa ta qt fu fl tot) (ek i) v v' at this
        rw [he] at this
        exact rel_ctors (S := S.withElems ek fa ta qt fu fl tot) (S' := S) rfl rfl hA this hk
    keyK := fun k ⟨A', hA', hk⟩ => by
      obtain ⟨E', h'⟩ := h.keyK k ⟨A', hA', hk⟩
      refine ⟨E', ?_⟩
      have e : Dom (Rel O P N R E T0 S k) = Dom (Rel O P N R E T0 (S.withElems ek fa ta qt fu fl tot) k) := by
        funext v
        exact propext (exists_congr fun v' =>
          ⟨fun hr => rel_ctors (S := S) (S' := S.withElems ek fa ta qt fu fl tot) rfl rfl hA' hr hk,
            fun hr => rel_ctors (S := S.withElems ek fa ta qt fu fl tot) (S' := S) rfl rfl hA' hr hk⟩)
      rw [e]
      exact h' }

/-- The invariants of a sort have the same truth on values that relate alike in a signature with
other elements, at a kind without functions. -/
theorem invAlike_move {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {s : Id} {args : List Ty}
    {k : Kind} {A : Id → Bool} (hA : S.fo A) (hk : foKind A k = true)
    (h : InvAlike O Ps P N R E T0 S s args k) :
    InvAlike O Ps P N R E T0 (S.withElems ek fa ta qt fu fl tot) s args k :=
  fun g hg v v' hv => h g hg v v' (rel_ctors (S := S.withElems ek fa ta qt fu fl tot) (S' := S) rfl rfl hA hv hk)

/-- So do the predicates of `pred`, at kinds without functions. -/
theorem predsAlike_move {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty}
    {pred : Kind → Id → Expr → Expr → Prop} {tys tys' : List TypeBinding} {A : Id → Bool}
    (hA : S.fo A) (hk : ∀ k x p p', pred k x p p' → foKind A k = true)
    (h : PredsAlike O Ps P N R E T0 S pred tys tys') :
    PredsAlike O Ps P N R E T0 (S.withElems ek fa ta qt fu fl tot) pred tys tys' :=
  fun k x p p' hp vars vars' v v' hv =>
    h k x p p' hp vars vars' v v' (rel_ctors (S := S.withElems ek fa ta qt fu fl tot) (S' := S) rfl rfl hA hv
      (hk k x p p' hp))

end Move

/-! ## The elements of `sigOf C` -/

section Coverage
variable {C : Coverage}

/-- The kinds of the elements of `sigOf C`: those of the coverage, as `base_of` reads them, then the
kinds of the types of the others. -/
noncomputable def κOf (C : Coverage) (i : Nat) : Kind :=
  if i < top C then elemKindAt C.sig i else kindOf (K_of C) (elemsAt C i)

/-- What the coverage gives of the elements past its own: the kinds of their types mention only its
elements, and the kinds of the sorts that quantifiers range over and of the predicates of their
fields have no functions. -/
def belowCheck (C : Coverage) : Bool :=
  (List.range (top C)).all (fun i => kindBelow (top C) (elemKindAt C.sig i)) &&
    C.ranges.all (fun (_, _, k) => kindBelow (top C) k && foKind (foOf C.sig) k) &&
    C.sig.ctors.all (fun (_, _, fs) => kindsBelow (top C) (fs.map Prod.snd)) &&
    C.sig.pctors.all (fun (_, _, fs) => kindsBelow (top C) (fs.map Prod.snd)) &&
    C.refs.all (fun (_, _, _, _, rs) => rs.all fun (k, _, _, _) => foKind (foOf C.sig) k)

theorem elemsAt_lt {i : Nat} (h : i < top C) : elemsAt C i = elemTy C.elems i := by
  simp only [elemsAt, h, ↓reduceIte]

theorem κOf_lt {i : Nat} (h : i < top C) : κOf C i = elemKindAt C.sig i := by
  simp only [κOf, h, ↓reduceIte]

theorem elems_none {i : Nat} (h : ¬ i < top C) : C.sig.elems[i]? = none :=
  List.getElem?_eq_none (by simp only [top] at h; omega)

/-- The elements past those of the coverage are of types of `okTy`, or integers. -/
theorem elemsAt_ge {i : Nat} (h : ¬ i < top C) :
    erase (elemsAt C i) = elemsAt C i ∧ noBag C.names (elemsAt C i) = true ∧
      foKind (foOf C.sig) (kindOf (K_of C) (elemsAt C i)) = true := by
  simp only [elemsAt, h, ↓reduceIte]
  split
  · rename_i hok
    simp only [okTy, Bool.and_eq_true] at hok
    exact ⟨erase_erase _, hok.1, by rw [kindOf_K]; exact hok.2⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem sigOf_elemKind_lt {i : Nat} (h : i < top C) : (sigOf C).elemKind i = C.sig.sig.elemKind i := by
  simp only [sigOf, h, ↓reduceIte]

theorem sigOf_elemKind_ge {i : Nat} (h : ¬ i < top C) : (sigOf C).elemKind i = κOf C i := by
  simp only [sigOf, κOf, h, ↓reduceIte]

theorem sig_elemKind_ge {i : Nat} (h : ¬ i < top C) : C.sig.sig.elemKind i = .elem i := by
  simp only [CSig.sig, elems_none h]

theorem sig_flatElem_ge {i : Nat} (h : ¬ i < top C) : C.sig.sig.flatElem i = false := by
  simp only [CSig.sig, elems_none h]

theorem sig_quant_ge {i : Nat} (h : ¬ i < top C) : C.sig.sig.quant i = false := by
  simp only [CSig.sig, elems_none h]

theorem sigOf_quant_lt {i : Nat} (h : i < top C) : (sigOf C).quant i = C.sig.sig.quant i := by
  simp only [sigOf, h, ↓reduceIte]

/-- Quantifiers range over the elements past those of the coverage that are type parameters. -/
theorem sigOf_quant_ge {i : Nat} (h : ¬ i < top C) (hq : (sigOf C).quant i = true) :
    ∃ a, elemsAt C i = .TypeParameter a ∧ κOf C i = .other a := by
  simp only [sigOf, h, ↓reduceIte] at hq
  have hκ : κOf C i = kindOf (K_of C) (elemsAt C i) := by simp only [κOf, h, ↓reduceIte]
  cases he : elemsAt C i with
  | TypeParameter a =>
    refine ⟨a, rfl, ?_⟩
    simp only [he, isTParam, Option.isNone_iff_eq_none] at hq
    rw [hκ, he]
    simp only [Encoded.kindOf, K_of, K0]
  | _ => simp [he, isTParam] at hq

end Coverage

/-- The typing in the encoded program at the encodings of the types of elements that quantifiers may
range over is determined. -/
def ElemsFixed (O : Oracle) (C : Coverage) (Re : InputRead) : Prop :=
  ∀ T k, ElemOf (sigOf C) C.names (fun _ => false) (fun s args k => (s, args, k) ∈ C.ranges) (elemsAt C)
    (κOf C) T k → erase T = T → noBag C.names T = true → ∀ n, Fixed O Re.program (encTy C.names T) n

open Inox.Local in
/-- What `Coverage.encoded` assumes of the elements of bags (`Base`), in the signature `sigOf C` of
the encoder of the coverage and with the elements `elemsAt C`, from the checks of the coverage and
what the programs give of its signature: the definitions of its constructors and sorts, that they
have no functions in them (`hA`) and the bags whose equality needs no more fuel (`hf`), the
functions that predicates call (`hC`), and the invariants (`hI`) and predicates (`hR`) of the sorts
that quantifiers range over. -/
theorem base_sigOf {O : Oracle} (hO : O.Sound) {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (hTW : O.Answered) (hSo : C.sig.sig.Ok) (hnames : C.names = L.N)
    (hb : bagsCheck L.N L.inv L.bi L.eq L.b1 L.b2 Re.program = true) (hel : elemsOk C = true)
    (hF : rangesCheck L.N C.sig C.refs (elemTy C.elems) C.ranges R0.program Re.program = true)
    (hcmp : (C.sig.cmpArgs.isEmpty || R0.extEq == Re.extEq) = true) (hp : C.sig.preds = [])
    (hbl : belowCheck C = true)
    (hC : Inox.CallPred.Same C.sig.sig.calls R0.program Re.program)
    (cS : ∀ c s fs, C.sig.sig.ctors c = some (s, fs) → CtorIn C.sig.sig.invs c s fs R0.program)
    (cP : ∀ c s fs, C.sig.sig.ctors c = some (s, fs) → CtorIn C.sig.sig.invs c s fs Re.program)
    (pS : ∀ c s fs, C.sig.sig.pctors c = some (s, fs) → CtorIn C.sig.sig.invs c s fs R0.program)
    (pP : ∀ c s fs, C.sig.sig.pctors c = some (s, fs) → CtorIn C.sig.sig.invs c s fs Re.program)
    (hm : ∀ f g, C.sig.sig.merge = some (f, g) → MergeIn f g (C.sig.sig.mergeTys (elemsAt C)) Re.program)
    (sS : SortsIn C.sig.sig.sorts C.sig.sig.invs R0.program)
    (sP : SortsIn C.sig.sig.sorts C.sig.sig.invs Re.program)
    (hA : C.sig.sig.fo (foOf C.sig))
    (hf : ∀ i, C.sig.sig.flatElem i = true → Nb C.sig.sig (elemKindAt C.sig i))
    (hI : ∀ {R E}, BaseCore O R0.program Re.program C.names R E (elemsAt C)
      C.sig.sig L.inv L.bi L.eq L.b1 L.b2 → ∀ s args k, (s, args, k) ∈ C.ranges →
        InvAlike O R0.program Re.program C.names R E (elemsAt C) C.sig.sig s args k)
    (hR : ∀ {R E}, BaseCore O R0.program Re.program C.names R E (elemsAt C)
      C.sig.sig L.inv L.bi L.eq L.b1 L.b2 → ∀ s args tps, args.length = tps.length →
        PredsAlike O R0.program Re.program C.names R E (elemsAt C) C.sig.sig
          (fun k x p p' => (k, x, p, p') ∈ refsFor C.refs s args tps) (bind_types tps args [])
            (bind_types tps (encTys C.names args) [])) :
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C))
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      L.inv L.bi L.eq L.b1 L.b2 ∧
      ElemsFixed O C Re := by
  unfold ElemsFixed
  rw [hnames] at hI hR ⊢
  obtain ⟨hN, hP, hS, hQ, -, -, h12, hW, hoT, hoW⟩ := bagsCheck_sound hb
  have ok := fun i => by
    have h := elemOk_all hel i
    simp only [elemOk, Bool.and_eq_true] at h
    exact h
  simp only [belowCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbl
  obtain ⟨⟨⟨⟨hbe, hbr⟩, hbc⟩, hbp⟩, hbf⟩ := hbl
  have hbe : ∀ i, i < top C → kindBelow (top C) (elemKindAt C.sig i) = true := hbe
  have hT : ∀ i, i < top C → elemsAt C i = elemTy C.elems i := fun i h => elemsAt_lt h
  have hκ : ∀ i, i < top C → κOf C i = elemKindAt C.sig i := fun i h => κOf_lt h
  have hE : ∀ i, C.sig.sig.elemKind i = .elem i ∨ ((sigOf C).elemKind i = C.sig.sig.elemKind i ∧
      foKind (foOf C.sig) (C.sig.sig.elemKind i) = true) := fun i => by
    by_cases hi : i < top C
    · rcases elemKind_or _ (elemOk_all hel i) with h | h
      · exact .inl h
      · exact .inr ⟨sigOf_elemKind_lt hi, h ▸ (ok i).1.1.2⟩
    · exact .inl (sig_elemKind_ge hi)
  have hsF := sortsOf_move (ek := (sigOf C).elemKind) (fa := (sigOf C).funsAt)
    (ta := (sigOf C).totalAt) (qt := (sigOf C).quant) (fu := (sigOf C).funs) (fl := (sigOf C).flat)
    (tot := (sigOf C).total) (T0' := elemsAt C) (κ' := κOf C) hT hκ hbe
    (fun s args k h => (hbr _ h).1)
    (fun c s fs h => hbc _ (lookup_mem h))
    (fun c s fs h => hbp _ (lookup_mem h)) (rangesCheck_sound hF)
  exact base_exists_fixed (S := sigOf C) (κ := κOf C) (A := foOf C.sig) (oks := fun _ => false)
    hO hTW hN hP hS hW hoT hoW hQ h12 hSo hC
    cS cP pS pP hm sS sP
    (fun i => by
      by_cases hi : i < top C
      · rw [sigOf_elemKind_lt hi, κOf_lt hi]; exact elemKind_or _ (elemOk_all hel i)
      · exact .inr (sigOf_elemKind_ge hi))
    hA
    (fun i => by
      by_cases hi : i < top C
      · rw [κOf_lt hi]; exact (ok i).1.1.2
      · simp only [κOf, hi, ↓reduceIte]; exact (elemsAt_ge hi).2.2)
    (fun i h => by
      by_cases hi : i < top C
      · rw [κOf_lt hi]; exact hf i h
      · change C.sig.sig.flatElem i = true at h
        rw [sig_flatElem_ge hi] at h; cases h)
    (fun ⟨ks, hks⟩ => by
      have hne : C.sig.cmpArgs.isEmpty = false := by
        have hks : C.sig.cmpArgs.any (kindsEq ks) = true := hks
        cases hl : C.sig.cmpArgs with
        | nil => simp [hl] at hks
        | cons => rfl
      simp only [hne, Bool.false_or, beq_iff_eq] at hcmp
      simp only [InputRead.program, ComparesFns, hcmp])
    (fun i => Inox.Bridge.resolve_empty hO _)
    (fun i => by
      by_cases hi : i < top C
      · rw [hT i hi]; exact tyEq_eq (ok i).1.1.1.1.2
      · exact (elemsAt_ge hi).1)
    (fun i => by
      by_cases hi : i < top C
      · rw [hT i hi, ← hnames]; exact (ok i).1.1.1.2
      · rw [← hnames]; exact (elemsAt_ge hi).2.1)
    (plainSorts_none _) (plainSorts_none _) hsF (rangesCheck_moves hF hO)
    (fun hB s args k hr =>
      invAlike_move hA (hbr _ hr).2 (hI (BaseCore.restrict hA hE hB) s args k hr))
    (fun hB s args _ tps _ hl => predsAlike_move hA
      (fun k x p p' h => by
        obtain ⟨L', rs, hm', hr'⟩ := refsFor_mem h
        exact hbf _ hm' _ hr')
      (hR (BaseCore.restrict hA hE hB) s args tps hl))
    (fun i hi => by
      by_cases hlt : i < top C
      swap
      · obtain ⟨a, he, hk⟩ := sigOf_quant_ge hlt hi
        rw [he, hk]
        exact ⟨.tparam a, fun _ => rfl⟩
      rw [sigOf_quant_lt hlt] at hi
      have h := (ok i).2
      simp only [show C.sig.sig.quant i = true from hi, Bool.not_true, Bool.false_or] at h
      rw [Bool.and_eq_true] at h
      rw [hT i hlt, hκ i hlt]
      refine ⟨elemOf_move hT hκ hbe (hnames ▸ elemOfCheck_sound _ h.1) (hbe i hlt), fun he => ?_⟩
      rw [sigOf_elemKind_lt hlt] at he
      simpa [he] using h.2)
    (fun _ _ _ _ _ ⟨_, h, _⟩ => by simp [hp] at h)

/-- `base_sigOf` where the coverage is checked (`coverCheck`), for a coverage without predicates of
refined types, given its functions at the elements `elemsAt C` (`hFs`, from `funsDefs_elemsAt`) and the interpretations of the
encoded input (`hi`). -/
theorem coverCheck_base_sigOf {O : Oracle} (hO : O.Sound) (hTW : O.Answered) {L : BagLink}
    {C : Coverage} (hok : C.Ok) {R0 Re : InputRead} (h : coverCheck L C R0 Re = true)
    (hp : C.sig.preds = []) (hbl : belowCheck C = true)
    (hFs : C.FunsDefs O R0.program Re.program (elemsAt C)) (hi : Interprets Re.interps (mergeInterps C.sig Re)) :
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C))
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      L.inv L.bi L.eq L.b1 L.b2 ∧
      ElemsFixed O C Re := by
  have e : C.sig.noPreds = C.sig := by unfold CSig.noPreds; rw [← hp]
  have hpl : C.plain = C := by simp only [Coverage.plain, e]
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnames, hb⟩, hsig⟩, hel⟩, hF⟩, -⟩, hcmp⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [hpl] at hel hsig
  rw [e] at hF
  simp only [programsCheck, Bool.and_eq_true] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨hm, hfo⟩, hnb⟩, hc0⟩, hce⟩, hs0⟩, hse⟩, -⟩ := hsig
  have hTe : ∀ i T, (i, T) ∈ C.elems → O.resolve [] T = elemsAt C i := by
    intro i T hm
    have h := hel
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    have hi := h.1 _ hm
    rw [elemsAt_lt hi.1]
    exact (elems_at hO hel).1 i T hm
  have ok := fun i => by
    have h := elemOk_all hel i
    simp only [elemOk, Bool.and_eq_true] at h
    exact h
  exact base_sigOf hO hTW (sigOk_sound (S := C.sig) hok.1) hnames hb hel hF hcmp hp hbl
    (Coverage.funs_parts hok hFs).2.2
    (ctors_of hc0) (ctors_of hce) (pctors_of hc0) (pctors_of hce)
    (fun f g h => mergeIn_of hm hi _ f g h) (sorts_of hs0) (sorts_of hse)
    (fo_of hfo)
    (fun i hi => ⟨nbOf C.sig, nb_of hnb, by simpa [hi] using (ok i).1.2⟩)
    (fun hB s args k hr => by
      have := C.invs hok (e ▸ hB) hFs hTe hr
      rwa [e] at this)
    (fun hB s args tps hl => by
      have := C.fields hok (e ▸ hB) hFs hTe (s := s) hl
      rwa [e] at this)

/-- The constructors of `sigOf C` have no functions in their fields, and nor do the kinds of the
elements that quantifiers range over, where the checks hold. -/
theorem coverCheck_fo_sigOf {L : BagLink} {C : Coverage} {R0 Re : InputRead}
    (h : coverCheck L C R0 Re = true) (hp : C.sig.preds = []) :
    (sigOf C).fo (foOf C.sig) ∧
      ∀ i, (sigOf C).quant i = true → foKind (foOf C.sig) ((sigOf C).elemKind i) = true := by
  have e : C.sig.noPreds = C.sig := by unfold CSig.noPreds; rw [← hp]
  have hpl : C.plain = C := by simp only [Coverage.plain, e]
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsig⟩, hel⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  rw [hpl] at hel hsig
  simp only [programsCheck, Bool.and_eq_true] at hsig
  obtain ⟨⟨⟨⟨⟨⟨⟨-, hfo⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hsig
  refine ⟨fo_of hfo, fun i hq => ?_⟩
  by_cases hi : i < top C
  · rw [sigOf_elemKind_lt hi]
    have ok := elemOk_all hel i
    rcases elemKind_or _ ok with h | h
    · rw [h]; rfl
    · simp only [elemOk, Bool.and_eq_true] at ok
      rw [h]
      exact ok.1.1.2
  · obtain ⟨a, -, hk⟩ := sigOf_quant_ge hi hq
    rw [sigOf_elemKind_ge hi, hk]; rfl

end Inox.BagInput
