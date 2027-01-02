/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.RefBack
public import Inox.RefSame
public import Inox.PairBack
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
# Bags of refined elements whose encodings are typed

A function that a quantifier ranges over may give bags of refined elements, such as those of
`Int → Bag[{y : Int | 0 < y}]`. Where its encoding gives a tree of the encoded type, whose keys all satisfy the
refinement, the bag that relates to it has elements that do too: each element relates to an element of a positive
multiplicity in the tree, which, as the elements are compared as they are (`baseRef`), is a key of the tree.
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags Inox.Typing Inox.Local Inox.TypeFree

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hT : O.Answered) {Te : Nat → Ty → Prop} {D : Id → List Ty → List Ty → Kind → Prop}
  (hT0 : TysAt O N S.quant Te T0 [] [])
include hB hT hT0

/-- A value of a type of `RefArg` that is compared as it is is of the type where it is of the type without its
refinements and relates to a value of the encoded type, in variables that relate. -/
theorem RefArg.back_base {Γ : List (Id × Kind)} {A A' : Ty} {k : Kind} (h : RefArg S N Te D Γ A A' k)
    (hb : baseRef A' = true) : ∀ vars vars', RelEnv O P N R E T0 S Γ vars vars' → ∀ x x',
      Rel O P N R E T0 S k x x' → O.has_type Ps (.Env [] vars) x (erase A) = true →
      O.has_type P (.Env [] vars') x' A' = true → O.has_type Ps (.Env [] vars) x A = true := by
  have hO := hB.sound
  induction h with
  | base he _ => intro vars vars' _ x x' _ hx _; rwa [he] at hx
  | @refine Γ t t' k y p p' _ hp ih =>
    intro vars vars' hΓ x x' hr hx hx'
    obtain ⟨h1, h2⟩ := (refine_iff hO hT _ _ _ _ _ _ _).1 hx'
    have e := (hB.refined _ _ _ _ _ _ hp _ _ hT0 vars vars' hΓ x x' hr).2.2
    exact (refine_iff hO hT _ _ _ _ _ _ _).2 ⟨ih hb vars vars' (.nil vars vars') x x' hr hx h1, e ▸ h2⟩
  | tupleNil | tupleCons | bag | set | map | sigmaLast | sigmaCons | inst => simp [baseRef] at hb

/-- **A bag of refined elements is of its type where its encoding is**, as it is of the type without the
refinements, where the elements are compared as they are. -/
theorem resBag_back {A A' : Ty} {i : Nat} {k : Kind} (h : RefArg S N Te D [] A A' k) (hk : BagKind S i k)
    (hb : baseRef A' = true) {vars vars' : List Binding} {v v' : Value} (hr : RelE O P N R E T0 S (.bag i) v v')
    (hv : O.has_type Ps (.Env [] vars) v (.BagType (erase A)) = true)
    (hv' : O.has_type P (.Env [] vars') v' (.ADTType N.wbag [A']) = true) :
    O.has_type Ps (.Env [] vars) v (.BagType A) = true := by
  have hO := hB.sound
  have r0 := Inox.Bridge.resolve_empty hO
  obtain ⟨w', hr, q⟩ := hr
  rw [← has_type_ev hT q] at hv'
  cases hr with
  | bag _ b xs c args hxs henc _ _ hto =>
  obtain ⟨c3, args3, e3, -, ht3, -⟩ := wrap_of_typed hO hT hB.names hB.bags hB.sort hB.onlyTrees hB.wrap
    hB.onlyWrap hv'
  simp only [Value.ADTV.injEq, List.cons.injEq] at e3
  obtain ⟨-, eP, ⟨rfl, -, rfl⟩, -⟩ := e3
  rw [← eP] at ht3
  obtain ⟨d0, ks, sh⟩ := ht3.shape
  obtain ⟨b', xs', e, hb', hel, hd⟩ := (bag_typed_iff hO hT).1 hv
  simp only [Value.BagV.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine (bag_typed_iff hO hT).2 ⟨b, xs, rfl, by simpa only [env_types, r0, erase_erase] using hb',
    fun x n hm => ⟨(hel x n hm).1, ?_⟩, hd⟩
  obtain ⟨x'', hx⟩ := canon_key hxs hm
  obtain ⟨d, m⟩ := henc.2 x x'' hx
  rw [mult_mem (hB.keyS i hk.2) hxs hm] at m
  obtain ⟨key, hkey, hq⟩ := mult_pos_key m hto (hel x n hm).1 sh
  have t1 := baseRef_eq hO hT hb d key x'' (shape_keys sh key hkey) (hq d (Int.le_refl _))
  have hx' : Rel O P N R E T0 S k x x'' := by
    have hfo := hk.2
    rcases hk.1 with rfl | rfl
    · exact .elem i x x'' hx
    · exact hB.relK i hfo x x'' hx
  exact h.back_base hB hT hT0 hb vars [] (.nil vars []) x x'' hx' (hel x n hm).2 t1

end

section
variable (hB : Base O Ps P N R E T0 S inv bi eq b1 b2)
include hB

/-- The typing of values at a sort is the same in any variables. -/
theorem sort_typed_vars {Q : Program} {s : Id} {args : List Ty} {v : Value}
    (hw : ∀ vars, O.WF (.has_type Q (.Env [] vars) v (.ADTType s args))) (vars vars' : List Binding) :
    O.has_type Q (.Env [] vars) v (.ADTType s args) = O.has_type Q (.Env [] vars') v (.ADTType s args) := by
  have d := (hB.sound.det_answer (hw vars)).of_rhs (q' := .has_type Q (.Env [] vars') v (.ADTType s args)) fun qa => by
    cases v <;> rfl
  exact (hB.sound.det d).symm

variable (hSo : S.Ok) (hC : Inox.CallPred.Same S.calls Ps P) (hT : O.Answered) {Te : Nat → Ty → Prop}
  {D : Id → List Ty → List Ty → Kind → Prop} (hT0 : TysAt O N S.quant Te T0 [] [])
  {pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop} {okS okP : Id → Bool}
  (hI : RefSorts O Ps P N R E T0 S Te D pred okS okP)
include hSo hC hT hT0 hI

/-- The types `t` and `t'` of a field, of the kind `k`, are a bag of refined elements and its encoding, whose
elements are compared as they are (`baseRef`): an encoding of such a bag is of its type where it is `Dropped`
(`sumTree_typed`), and a bag of the input is where its encoding is (`resBag_back`). -/
def ResField (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (D : Id → List Ty → List Ty → Kind → Prop) (t t' : Ty)
    (k : Kind) : Prop :=
  ∃ A A' i k', t = .BagType A ∧ t' = .ADTType N.wbag [A'] ∧ k = .bag i ∧ RefArg S N Te D [] A A' k' ∧ BagKind S i k' ∧
    Te i (erase A) ∧ baseRef A' = true

/-- The type `F` of a field in the input and that in its encoding, `F'`, as `InstField` says, of the types of
`RefSame` or bags of `ResField`. -/
def TidyField (S : Sig) (N : Names) (Te : Nat → Ty → Prop) (D D' : Id → List Ty → List Ty → Kind → Prop)
    (pred : Kind → Id → Expr → Expr → Prop) (okS okP : Id → Bool) (tps : List Id) (args args' : List Ty)
    (F F' : Ty) (k : Kind) : Prop :=
  ∃ B, FieldEnc N (pred k) F F' B ∧ plainTy okS (fun a => ((tps.zip args).lookup a).isSome) B = true ∧
    plainTy okP (fun a => ((tps.zip args').lookup a).isSome) (encTy N B) = true ∧
      (RefSame S N Te D' [] (fieldAt tps args B) (fieldAt tps args' (encTy N B)) k ∨
        ResField S N Te D (fieldAt tps args B) (fieldAt tps args' (encTy N B)) k)

/-- The sorts of `Dt` at type arguments are ones of `D` whose fields are of the types of `RefSame`, with the sorts
of `D'`, or, where the sort has an invariant only in the encoded program that checks them (`encChecks`), bags of
refined elements of `ResField`. -/
structure TidyInsts (Ps P : Program) (S : Sig) (N : Names) (Te : Nat → Ty → Prop)
    (D D' Dt : Id → List Ty → List Ty → Kind → Prop) (pred : Id → List Ty → List Id → Kind → Id → Expr → Expr → Prop)
    (okS okP : Id → Bool) : Prop where
  sub : ∀ s args args' k, Dt s args args' k → D s args args' k
  fields : ∀ s args args' k tps, Dt s args args' k → SortDef Ps s tps (S.invs s) → ∀ c ps, CtorDef Ps c s ps →
    ∃ ps' ks, CtorDef P c s ps' ∧ CtorKind S c s args k ks ∧
      FieldsRel (TidyField S N Te D D' (pred s (erase_all args) tps) okS okP tps args args') ps ps' ks ∧
      ∀ (j : Nat) F F' k', (ps.map paramTy)[j]? = some F → (ps'.map paramTy)[j]? = some F' → ks[j]? = some k' →
        SameField S N Te D' (pred s (erase_all args) tps) okS okP tps args args' F F' k' ∨
          (S.encInvs s ≠ S.invs s ∧ (S.encChecks c)[j]? = some true)

/-- **The values of the sorts of `Dt` that relate to typed values are of the sort exactly where their encodings are of
the encoded one**: the fields are of `RefSame`, or bags of refined elements compared as they are (`ResField`), whose
encodings are `Dropped` as the invariant of the encoded sort checks them (`Rel.adt`, `Rel.app`). -/
theorem tidyInsts_below {D' Dt : Id → List Ty → List Ty → Kind → Prop} (hIs : SameInsts Ps P S N Te D D' pred okS okP)
    (hIt : TidyInsts Ps P S N Te D D' Dt pred okS okP) :
    ∀ (n : Nat) s args args' k, Dt s args args' k →
      ∀ vars vars', SameTyped O Ps P N R E T0 S n vars vars' (.ADTType s args) (.ADTType s args') k := by
  have hO := hB.sound
  have rs0 := Inox.Bridge.resolve_all_empty hO
  intro n
  cases n with
  | zero => exact fun _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n =>
  intro s args args' k hs vars vars' v v' hz hr hv hv'
  have hs0 := hIt.sub _ _ _ _ hs
  obtain ⟨tps, h⟩ := hI.inst s args args' k hs0
  have a0 : erase_all (erase_all args) = erase_all args := erase_all_erase_all _
  have eS : ErasedAlike O (bind_types tps args []) (bind_types tps (erase_all args) []) :=
    erasedAlike_bind hO tps _ _ (by rw [rs0, rs0, a0])
  have eP : ErasedAlike O (bind_types tps args' []) (bind_types tps (encTys N (erase_all args)) []) :=
    erasedAlike_bind hO tps _ _ (by rw [rs0, rs0, h.erased, erase_all_enc, a0])
  have l0 : (erase_all args).length = tps.length := by rw [length_erase_all, h.len]
  simp only [erase, encTy] at hv hv'
  obtain ⟨_, _, i1, i2, -⟩ := hI.sortsS s h.fineS
  obtain ⟨_, _, j1, j2, -⟩ := hI.sortsP s h.fineP
  obtain ⟨c, tys, vs, ps, rfl, hc, p1, e1⟩ := adt_args_iff hO hT h.sortS
    (fun g hg => i2 g ((sortDef_eq i1 h.sortS).2.trans hg)) a0 hv
  obtain ⟨c', tys', vs', ps', rfl, hc', p2, e2⟩ := adt_args_iff hO hT h.sortP
    (fun g hg => j2 g ((sortDef_eq j1 h.sortP).2.trans hg))
    (by rw [h.erased, erase_all_enc, a0] : erase_all (encTys N (erase_all args)) = erase_all args') hv'
  obtain ⟨ps2, ks, hc2, hk, hF, hX⟩ := hIt.fields s args args' k tps hs h.sortS c ps hc
  have ec : c = c' := by
    rcases hk with ⟨-, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases hr <;> rfl
  subst ec
  cases hc'.eq hc2
  rw [e1, e2]
  -- the typings of a field at its type and at the type without the refinements of the field
  have field : ∀ {F F' B k'}, FieldEnc N (pred s (erase_all args) tps k') F F' B →
      plainTy okS (fun a => ((tps.zip args).lookup a).isSome) B = true →
      plainTy okP (fun a => ((tps.zip args').lookup a).isSome) (encTy N B) = true → ∀ vars vars' w w',
      O.has_type Ps (.Env (bind_types tps (erase_all args) []) vars) w F = true →
      O.has_type P (.Env (bind_types tps (encTys N (erase_all args)) []) vars') w' F' = true →
      (O.has_type Ps (.Env (bind_types tps args []) vars) w F = true ↔ O.has_type Ps (.Env [] []) w (fieldAt tps args B) = true) ∧
      (O.has_type P (.Env (bind_types tps args' []) vars') w' F' = true ↔
        O.has_type P (.Env [] []) w' (fieldAt tps args' (encTy N B)) = true) ∧
      O.has_type Ps (.Env [] []) w (erase (fieldAt tps args B)) = true ∧
      O.has_type P (.Env [] []) w' (encTy N (erase (fieldAt tps args B))) = true := by
    intro F F' B k' f1 f2 f3 vars vars' w w' hv hv'
    obtain ⟨g1, g2⟩ := f1.refines (H := HoldsErased O Ps) (H' := HoldsErased O P)
      fun x p p' hx => hI.moves s args args' k tps hs0 h.sortS k' x p p' hx
    obtain ⟨eB, e⟩ := fieldEnc_erase (tps := tps) a0 f1
    have e0 : erase (fieldAt tps (erase_all args) B) = fieldAt tps (erase_all args) B := by rw [← e, erase_erase]
    have eA : erase (fieldAt tps args B) = fieldAt tps (erase_all args) B := by
      have := eS.resolve hO B
      rwa [resolve_field hO h.len eB, resolve_field hO l0 eB, e0] at this
    refine ⟨field_args_iff hO hT hI.sortsS.plain eS g1 f2 hv, field_args_iff hO hT hI.sortsP.plain eP g2 f3 hv', ?_, ?_⟩
    · rw [eA, ← (field_typing hO hT l0 eB e0 Ps vars w).1]; exact g1.typed hO hT hv
    · rw [eA, ← (field_typing_enc hO hT l0 eB e0 P vars' w').1]; exact g2.typed hO hT hv'
  -- a field of `RefSame`
  have same : ∀ {F F' B k'}, FieldEnc N (pred s (erase_all args) tps k') F F' B →
      plainTy okS (fun a => ((tps.zip args).lookup a).isSome) B = true →
      plainTy okP (fun a => ((tps.zip args').lookup a).isSome) (encTy N B) = true →
      RefSame S N Te D' [] (fieldAt tps args B) (fieldAt tps args' (encTy N B)) k' → ∀ vars vars' w w', sizeOf w < n →
      Rel O P N R E T0 S k' w w' →
      O.has_type Ps (.Env (bind_types tps (erase_all args) []) vars) w F = true →
      O.has_type P (.Env (bind_types tps (encTys N (erase_all args)) []) vars') w' F' = true →
      (O.has_type Ps (.Env (bind_types tps args []) vars) w F = true ↔
        O.has_type P (.Env (bind_types tps args' []) vars') w' F' = true) := by
    intro F F' B k' f1 f2 f3 f4 vars vars' w w' hw hr hv hv'
    obtain ⟨q1, q2, t1, t2⟩ := field f1 f2 f3 vars vars' w w' hv hv'
    rw [q1, q2]
    exact refSame_below hB hT hT0 (sameInsts_below hB hT hT0 hI hIs n) f4 [] [] (.nil _ _) w w' hw hr t1 t2
  refine fieldsRel_same_at hO hT hF (m := n)
    (X := fun j w' => ∀ i, ks[j]? = some (.bag i) → S.encInvs s ≠ S.invs s → (S.encChecks c)[j]? = some true →
      Dropped N w')
    (fun {F F' k'} j hf g1 g2 g3 vars vars' w w' hw hr hx hv hv' => ?_) (rel_ctor_fields hk hr) (fun w hw => ?_)
    (fun j w' hj i hk' hE hck => ?_) _ _ p1 p2
  · rcases hX j F F' k' g1 g2 g3 with ⟨B, f1, f2, f3, f4⟩ | ⟨hE, hck⟩
    · exact same f1 f2 f3 f4 vars vars' w w' hw hr hv hv'
    obtain ⟨B, f1, f2, f3, f4 | ⟨A, A', i, k'', hA, hA', rfl, hra, hbk, hte, hb⟩⟩ := hf
    · exact same f1 f2 f3 f4 vars vars' w w' hw hr hv hv'
    obtain ⟨q1, q2, t1, -⟩ := field f1 f2 f3 vars vars' w w' hv hv'
    rw [q1, q2, hA', hA]
    rw [hA] at t1
    simp only [erase] at t1
    obtain ⟨-, hw, hAl⟩ := refArg_bag hB hSo hC hT hT0 hI hra hbk hte
    refine ⟨fun hv1 => ?_, fun hv1 => resBag_back hB hT hT0 hra hbk hb hr.toE t1 hv1⟩
    obtain ⟨tys, t, rfl, ht⟩ := hx i g3 hE hck
    exact sumTree_typed hB.toBaseCore hAl hw (fun fuel x y hx he => baseRef_eq hO hT hb fuel x y hx he) hr hv1 rfl ht []
  · have := List.sizeOf_lt_of_mem hw
    simp at hz
    omega
  · obtain ⟨u, hu, hd⟩ := rel_ctor_dropped hk hr hE j i hck hk'
    cases hj.symm.trans hu
    exact hd

/-- **The values of a sort at type arguments with refinements have encodings**, as an argument, and also as the result
of a function (`a`) where they are of it exactly where their encodings are of the encoded sort. -/
theorem inst_refEnc {a : Bool} {s : Id} {args args' : List Ty} {k : Kind}
    (h : RefArg S N Te D [] (.ADTType s args) (.ADTType s args') k)
    (hs : a = false → PosPair O Ps P N R E T0 S (erase (.ADTType s args)) k ∧
      ∀ n vars vars', SameTyped O Ps P N R E T0 S n vars vars' (.ADTType s args) (.ADTType s args') k)
    (Γ : List (Id × Kind)) : RefEnc O Ps P N R E T0 S a Γ (.ADTType s args) (.ADTType s args') k := by
  have al := (refArg_alike hB hSo hC hT hT0 hI h).1
  refine .of h.erased (fun ha vars vars' v v' _ hr htv hv => ?_) fun vars vars0 v _ hv => ?_
  · obtain ⟨hp, hs⟩ := hs ha
    have h1 := h.typed_erase hB hT hI vars v hv
    have h2 := hp vars vars' v v' hr htv.erase h1
    obtain ⟨⟨w', hw, hE⟩, -⟩ := hr
    rw [← has_type_ev hT hE] at h2 ⊢
    exact (hs _ vars vars' v w' (Nat.lt_succ_self _) hw h1 h2).1 hv
  · obtain ⟨v', t1, hr⟩ := al.fwd vars vars0 v hv
    exact ⟨v, v', Inox.Equivalent.eqv_refl v, hr, fun vars' _ =>
      (sort_typed_vars hB (fun vars => al.wfP vars v') vars' vars0).trans t1⟩

/-- **The values of a sort at type arguments with refinements and their encodings correspond in both directions**, as
arguments, and also as results of functions (`a`), as in `inst_refEnc`. -/
theorem inst_refDet {plain plainS : Ty → Prop} (hK : Keeps O P plain) (hKS : Keeps O Ps plainS) {a : Bool} {s : Id}
    {args args' : List Ty} {k : Kind} (h : RefArg S N Te D [] (.ADTType s args) (.ADTType s args') k)
    (hpS : plainS (erase (.ADTType s args))) (hp : plain (encTy N (erase (.ADTType s args))))
    (hs : a = false → (∀ r r', RelE O P N R E T0 S k r r' →
        admissible O Ps (O.lambdas Ps) (erase (.ADTType s args)) r = true →
          O.has_type P (.Env [] []) r' (encTy N (erase (.ADTType s args))) = true →
            O.has_type Ps (.Env [] []) r (erase (.ADTType s args)) = true) ∧
      ∀ n vars vars', SameTyped O Ps P N R E T0 S n vars vars' (.ADTType s args) (.ADTType s args') k)
    (Γ : List (Id × Kind)) : RefDet O Ps P N R E T0 S a Γ (.ADTType s args) (.ADTType s args') k := by
  have hO := hB.sound
  obtain ⟨al, -, hE⟩ := refArg_alike hB hSo hC hT hT0 hI h
  refine .of (fun vars vars' v' _ => hT.wfc (al.wfP vars' v')) (fun _ vars vars' v _ => hT.wfc (al.wfS vars v))
    (fun ha vars vars' v v' _ hr hc hv => ?_) (fun vars vars' v' _ hv => ?_) (fun vars v hv => ?_) fun vars' v' hv => ?_
  · obtain ⟨hb, hs⟩ := hs ha
    have h2 := hE vars' v' hv
    have h1 := hb v v' hr hc (by rwa [has_type_vars hO hT (by rw [erase_enc, erase_erase]) P [] vars'])
    rw [has_type_vars hO hT (erase_erase _) Ps [] vars] at h1
    obtain ⟨w', hw, q⟩ := hr
    rw [← has_type_ev hT q] at h2 hv
    exact (hs _ vars vars' v w' (Nat.lt_succ_self _) hw h1 h2).2 hv
  · obtain ⟨v, t1, hr⟩ := al.back vars vars' v' hv
    exact ⟨v, hr.toE, t1⟩
  · exact hKS.typed _ (erase_erase _) hpS _ _ (h.typed_erase hB hT hI vars v hv)
  · exact hK.typed _ (by rw [erase_enc, erase_erase]) hp _ _ (hE vars' v' hv)

end
end Inox.Encoded
