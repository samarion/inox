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

/-- The values of the sort `s` at the type arguments `args`, encoded as `args'`, that relate to typed values, up to
equivalence in the encoding, are of the sort where their encodings are of the encoded one, and, where the encodings are
tidy, conversely: the trees in their fields then give each key a positive multiplicity. -/
def TidyTyped (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (S : Sig) (s : Id) (args args' : List Ty) (k : Kind) : Prop :=
  ∀ vars vars' v w' v', Rel O P N R E T0 S k v w' → equiv_value w' v' = true →
    O.has_type Ps (.Env [] vars) v (erase (.ADTType s args)) = true →
    O.has_type P (.Env [] vars') w' (encTy N (erase (.ADTType s args))) = true →
      (Tidy O P N (keptAt N S) (.ADTType s args) v' → O.has_type Ps (.Env [] vars) v (.ADTType s args) = true →
        O.has_type P (.Env [] vars') w' (.ADTType s args') = true) ∧
      (O.has_type P (.Env [] vars') w' (.ADTType s args') = true → O.has_type Ps (.Env [] vars) v (.ADTType s args) = true)

/-- The sorts of `SameTyped` at every size are of `TidyTyped`. -/
theorem TidyTyped.of_same {s : Id} {args args' : List Ty} {k : Kind}
    (h : ∀ n vars vars', SameTyped O Ps P N R E T0 S n vars vars' (.ADTType s args) (.ADTType s args') k) :
    TidyTyped O Ps P N R E T0 S s args args' k := fun vars vars' v w' _ hr _ hv hv' =>
  have e := h (sizeOf v + 1) vars vars' v w' (Nat.lt_succ_self _) hr hv hv'
  ⟨fun _ => e.1, e.2⟩

/-- The tidy values of a sort that isn't `tidyFree` have fields of `FieldSums`. -/
theorem Tidy.fieldSums {ow : Bool → Ty → Bool} {s : Id} {ts : List Ty} {v : Value} (h : Tidy O P N ow (.ADTType s ts) v)
    (hf : tidyFree ow (.ADTType s ts) = false) : ∀ c tps vs, v = .ADTV c tps vs → FieldSums P N s tps c vs := by
  cases h with
  | free h => rw [hf] at h; cases h
  | adt _ h => exact h

theorem mem_zip_subst (σ : List Param) : ∀ {Fs : List Ty} {vs : List Value} {F : Ty} {v : Value},
    (F, v) ∈ Fs.zip vs → (subst_type σ F, v) ∈ (subst_types σ Fs).zip vs
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | G :: Fs, u :: vs, F, v, h => by
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, subst_types] at h ⊢
    rcases h with ⟨rfl, rfl⟩ | h
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr (mem_zip_subst σ h)

open Inox.Equivalent in
/-- A pair of the zip of types with values has a pair of the same type with an equivalent value in the zip with
equivalent values. -/
theorem mem_zip_equiv : ∀ {Fs : List Ty} {vs us : List Value} {F : Ty} {v : Value}, equiv_values vs us = true →
    (F, v) ∈ Fs.zip vs → ∃ u, (F, u) ∈ Fs.zip us ∧ equiv_value v u = true
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, h => by simp at h
  | _ :: _, _ :: _, [], _, _, q, _ => by simp at q
  | G :: Fs, w :: vs, u :: us, F, v, q, h => by
    rw [values_cons, Bool.and_eq_true] at q
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨u, by simp, q.1⟩
    · obtain ⟨u', hm, e⟩ := mem_zip_equiv q.2 h
      exact ⟨u', by simp only [List.zip_cons_cons, List.mem_cons]; exact .inr hm, e⟩

/-- The fields of a value of `FieldSums` are of `WSum` at the types of the fields of its constructor. -/
theorem fieldSums_zip {s c : Id} {tps : List Id} {I : Option Id} {ps : List Param} {tys : List Ty} {vs : List Value}
    (hs : SortDef P s tps I) (hc : CtorDef P c s ps) (hl : tys.length = tps.length) (h : FieldSums P N s tys c vs) :
    ∀ F v, (F, v) ∈ (param_types ps).zip vs → WSum N (subst_type (zip_params tps tys) F) v := by
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨s3, eqf, hs⟩ := hs
  obtain ⟨c1, hc⟩ := hc
  intro F v hm
  unfold FieldSums at h
  refine h _ ?_ _ _ (mem_zip_subst _ hm)
  simp [field_types, hc, hs, (Inox.Joined.same_arity_iff _ _).2 hl.symm]

open Classical in
/-- The type arguments of a value of a sort are those of the sort, without refinements. -/
theorem adt_tys (hO : O.Sound) (hT : O.Answered) {Q : Program} {vars : List Binding} {c s : Id} {tys args : List Ty}
    {vs : List Value} (hv : O.has_type Q (.Env [] vars) (.ADTV c tys vs) (.ADTType s args) = true) :
    tys = erase_all args := by
  have r0 := Inox.Bridge.resolve_all_empty hO
  cases Q with
  | Program fs cs ss is eqs ft =>
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type ..) hv)] at hv
  simp only [env_types, r0] at hv
  split at hv
  · split at hv
    · simp only [Bool.and_eq_true] at hv
      simpa [r0] using of_decide_eq_true hv.1.2
    · cases hv
  · cases hv

/-- `fieldsRel_same` in each direction, where the one from the input asks `X` of the fields of the encoding. -/
theorem fieldsRel_imp (hO : O.Sound) (hT : O.Answered) {rel : Ty → Ty → Kind → Prop} {X : Ty → Value → Prop}
    {e e0 e' e0' : List TypeBinding} {ps ps' : List Param} {ks : List Kind} (h : FieldsRel rel ps ps' ks)
    (hf : ∀ {F F' k}, rel F F' k → ∀ vars vars' v v', Rel O P N R E T0 S k v v' →
      O.has_type Ps (.Env e0 vars) v F = true → O.has_type P (.Env e0' vars') v' F' = true →
        (X F' v' → O.has_type Ps (.Env e vars) v F = true → O.has_type P (.Env e' vars') v' F' = true) ∧
        (O.has_type P (.Env e' vars') v' F' = true → O.has_type Ps (.Env e vars) v F = true)) :
    ∀ {vs vs' : List Value}, Rel O P N R E T0 S (.tuple ks) (.TupleV vs) (.TupleV vs') →
      ∀ vars vars', O.params_have_types Ps (.Env e0 vars) vs ps = true →
        O.params_have_types P (.Env e0' vars') vs' ps' = true →
          ((∀ F v, (F, v) ∈ (param_types ps').zip vs' → X F v) →
            O.params_have_types Ps (.Env e vars) vs ps = true → O.params_have_types P (.Env e' vars') vs' ps' = true) ∧
          (O.params_have_types P (.Env e' vars') vs' ps' = true → O.params_have_types Ps (.Env e vars) vs ps = true) := by
  induction h with
  | nil =>
    intro _ _ hr _ _ _ _
    cases hr
    exact ⟨fun _ _ => hT.params_up hO (by simp only [Oracle.rhsWith]),
      fun _ => hT.params_up hO (by simp only [Oracle.rhsWith])⟩
  | @cons x x' F F' k ps ps' ks hF _ ih =>
    intro _ _ hr vars vars' hv hv'
    cases hr with
    | @tupleCons _ _ w w' ws ws' r1 r2 =>
    obtain ⟨_, _, q, h1, h2⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv
    cases q
    obtain ⟨_, _, q, h1', h2'⟩ := (params_parts hO hT _ _ _ _ _ _).1 hv'
    cases q
    have a := hf hF vars vars' w w' r1 h1 h1'
    have b := ih r2 _ _ h2 h2'
    rw [params_parts hO hT, params_parts hO hT]
    constructor
    · rintro hx ⟨_, _, e, c, d⟩
      cases e
      refine ⟨_, _, rfl, a.1 (hx _ _ (by simp [param_types])) c, b.1 (fun G u hm => hx G u ?_) d⟩
      simp only [param_types, List.zip_cons_cons, List.mem_cons]
      exact .inr hm
    · rintro ⟨_, _, e, c, d⟩; cases e; exact ⟨_, _, rfl, a.2 c, b.2 d⟩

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

/-- **The values of the sorts of `Dt` that relate to typed values are of the sort where their encodings are of the
encoded one, and, where the trees in the fields of the encodings give their keys positive multiplicities, conversely**:
the fields are of `RefSame`, or bags of refined elements compared as they are (`ResField`). -/
theorem tidyInsts_typed {D' Dt : Id → List Ty → List Ty → Kind → Prop} (hIs : SameInsts Ps P S N Te D D' pred okS okP)
    (hIt : TidyInsts Ps P S N Te D D' Dt pred okS okP) {s : Id} {args args' : List Ty} {k : Kind}
    (hs : Dt s args args' k) {vars vars' : List Binding} {v v' : Value} (hr : Rel O P N R E T0 S k v v')
    (hv : O.has_type Ps (.Env [] vars) v (erase (.ADTType s args)) = true)
    (hv' : O.has_type P (.Env [] vars') v' (encTy N (erase (.ADTType s args))) = true) :
    ((∀ c tps vs, v' = .ADTV c tps vs → ∃ us, equiv_values vs us = true ∧ FieldSums P N s tps c us) →
        O.has_type Ps (.Env [] vars) v (.ADTType s args) = true → O.has_type P (.Env [] vars') v' (.ADTType s args') = true) ∧
      (O.has_type P (.Env [] vars') v' (.ADTType s args') = true → O.has_type Ps (.Env [] vars) v (.ADTType s args) = true) := by
  have hO := hB.sound
  have rs0 := Inox.Bridge.resolve_all_empty hO
  have hs0 := hIt.sub _ _ _ _ hs
  obtain ⟨tps, h⟩ := hI.inst s args args' k hs0
  have a0 : erase_all (erase_all args) = erase_all args := erase_all_erase_all _
  have eS : ErasedAlike O (bind_types tps args []) (bind_types tps (erase_all args) []) :=
    erasedAlike_bind hO tps _ _ (by rw [rs0, rs0, a0])
  have eP : ErasedAlike O (bind_types tps args' []) (bind_types tps (encTys N (erase_all args)) []) :=
    erasedAlike_bind hO tps _ _ (by rw [rs0, rs0, h.erased, erase_all_enc, a0])
  have l0 : (erase_all args).length = tps.length := by rw [length_erase_all, h.len]
  have a1 : erase_all (encTys N (erase_all args)) = erase_all args' := by rw [h.erased, erase_all_enc, a0]
  simp only [erase, encTy] at hv hv'
  obtain ⟨_, _, i1, i2, -⟩ := hI.sortsS s h.fineS
  obtain ⟨_, _, j1, j2, -⟩ := hI.sortsP s h.fineP
  obtain ⟨c, tys, vs, ps, rfl, hc, p1, e1⟩ := adt_args_iff hO hT h.sortS
    (fun g hg => i2 g ((sortDef_eq i1 h.sortS).2.trans hg)) a0 hv
  obtain ⟨c', tys', vs', ps', rfl, hc', p2, e2⟩ := adt_args_iff hO hT h.sortP
    (fun g hg => j2 g ((sortDef_eq j1 h.sortP).2.trans hg)) a1 hv'
  have htys := adt_tys hO hT hv'
  rw [a1] at htys
  obtain ⟨ps2, ks, hc2, hk, hF⟩ := hIt.fields s args args' k tps hs h.sortS c ps hc
  have ec : c = c' := by
    rcases hk with ⟨-, rfl, -⟩ | ⟨_, _, rfl, -⟩ <;> cases hr <;> rfl
  subst ec
  cases hc'.eq hc2
  rw [e1, e2]
  have key := fieldsRel_imp (X := fun F' w' => ∃ u, equiv_value w' u = true ∧
      WSum N (subst_type (zip_params tps (erase_all args')) F') u) (e := bind_types tps args [])
      (e' := bind_types tps args' []) hO hT hF
    (fun {F F' k'} ⟨B, f1, f2, f3, f4⟩ vars vars' w w' hr hv hv' => ?_) (rel_ctor_fields hk hr) _ _ p1 p2
  · refine ⟨fun hx => key.1 fun F w hm => ?_, key.2⟩
    have hl : tys'.length = tps.length := by
      rw [htys, h.erased, encTys_length, length_erase_all, h.len]
    obtain ⟨us, q, hu⟩ := hx c tys' vs' rfl
    obtain ⟨u, hm, e⟩ := mem_zip_equiv q hm
    have := fieldSums_zip h.sortP hc2 hl hu F u hm
    rw [htys] at this
    exact ⟨u, e, this⟩
  obtain ⟨g1, g2⟩ := f1.refines (H := HoldsErased O Ps) (H' := HoldsErased O P)
    fun x p p' hx => hI.moves s args args' k tps hs0 h.sortS k' x p p' hx
  obtain ⟨eB, e⟩ := fieldEnc_erase (tps := tps) a0 f1
  have e0 : erase (fieldAt tps (erase_all args) B) = fieldAt tps (erase_all args) B := by rw [← e, erase_erase]
  have eA : erase (fieldAt tps args B) = fieldAt tps (erase_all args) B := by
    have := eS.resolve hO B
    rwa [resolve_field hO h.len eB, resolve_field hO l0 eB, e0] at this
  rw [field_args_iff hO hT hI.sortsS.plain eS g1 f2 hv, field_args_iff hO hT hI.sortsP.plain eP g2 f3 hv']
  have t1 : O.has_type Ps (.Env [] []) w (erase (fieldAt tps args B)) = true := by
    rw [eA, ← (field_typing hO hT l0 eB e0 Ps vars w).1]; exact g1.typed hO hT hv
  have t2 : O.has_type P (.Env [] []) w' (encTy N (erase (fieldAt tps args B))) = true := by
    rw [eA, ← (field_typing_enc hO hT l0 eB e0 P vars' w').1]; exact g2.typed hO hT hv'
  rcases f4 with f4 | ⟨A, A', i, k'', hA, hA', rfl, hra, hbk, hte, hb⟩
  · have := refSame_iff hB hT hT0 hI hIs f4 (.nil [] []) hr t1 t2
    exact ⟨fun _ => this.1, this.2⟩
  · rw [hA] at t1 ⊢
    rw [hA']
    simp only [erase] at t1
    obtain ⟨-, hw, hAl⟩ := refArg_bag hB hSo hC hT hT0 hI hra hbk hte
    refine ⟨fun hx hv1 => ?_, fun hv1 => resBag_back hB hT hT0 hra hbk hb hr.toE t1 hv1⟩
    obtain ⟨u, e, hu⟩ := hx
    obtain ⟨tys, t, rfl, ht⟩ := wsum_wrap f1 hA' hu
    obtain ⟨ws, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 (Inox.Equivalent.eqv_symm e)
    match ws, q with
    | [t2], q =>
    simp only [Inox.Equivalent.values_cons, Bool.and_eq_true] at q
    exact sumTree_typed hB.toBaseCore hAl hw (fun fuel x y hx he => baseRef_eq hO hT hb fuel x y hx he) hr hv1 rfl (ht.ev q.1) []
    | [], q | _ :: _ :: _, q => simp at q

/-- The sorts of `Dt` at whose type arguments the encodings of values needn't be tidy everywhere (`tidyFree`) are of
`TidyTyped`: their tidy encodings have tidy trees in their fields (`Tidy.adt`). -/
theorem tidyInsts_tidyTyped {D' Dt : Id → List Ty → List Ty → Kind → Prop} (hIs : SameInsts Ps P S N Te D D' pred okS okP)
    (hIt : TidyInsts Ps P S N Te D D' Dt pred okS okP) {s : Id} {args args' : List Ty} {k : Kind}
    (hs : Dt s args args' k) (hf : tidyFree (keptAt N S) (.ADTType s args) = false) :
    TidyTyped O Ps P N R E T0 S s args args' k := by
  intro vars vars' v w' v' hr e hv hv'
  have t := tidyInsts_typed hB hSo hC hT hT0 hI hIs hIt hs hr hv hv'
  refine ⟨fun ht => t.1 fun c tps vs hw => ?_, t.2⟩
  subst hw
  obtain ⟨us, rfl, q⟩ := (Inox.Equivalent.eqv_iff _ _).1 e
  exact ⟨us, q, ht.fieldSums hf c tps us rfl⟩

/-- **The values of a sort at type arguments with refinements have encodings**, as an argument, and also as the result
of a function (`a`) where they are of it where their tidy encodings are of the encoded sort, and conversely
(`TidyTyped`). -/
theorem inst_refEnc {a : Bool} {s : Id} {args args' : List Ty} {k : Kind}
    (h : RefArg S N Te D [] (.ADTType s args) (.ADTType s args') k)
    (hs : a = false → PosPair O Ps P N R E T0 S (erase (.ADTType s args)) k ∧ TidyTyped O Ps P N R E T0 S s args args' k)
    (Γ : List (Id × Kind)) : RefEnc O Ps P N R E T0 S a Γ (.ADTType s args) (.ADTType s args') k := by
  have al := (refArg_alike hB hSo hC hT hT0 hI h).1
  refine .of h.erased (fun ha vars vars' v v' _ hr htv hv => ?_) fun vars vars0 v _ hv => ?_
  · obtain ⟨hp, hs⟩ := hs ha
    have h1 := h.typed_erase hB hT hI vars v hv
    have h2 := hp vars vars' v v' hr (htv.erase fun _ h => by simp only [keptAt, h, Inox.Input.tyEq, tyBeq_refl, Bool.true_or]) h1
    obtain ⟨⟨w', hw, hE⟩, -⟩ := hr
    rw [← has_type_ev hT hE] at h2 ⊢
    exact (hs vars vars' v w' v' hw hE h1 h2).1 htv hv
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
      TidyTyped O Ps P N R E T0 S s args args' k)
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
    exact (hs vars vars' v w' w' hw (Inox.Equivalent.eqv_refl _) h1 h2).2 hv
  · obtain ⟨v, t1, hr⟩ := al.back vars vars' v' hv
    exact ⟨v, hr.toE, t1⟩
  · exact hKS.typed _ (erase_erase _) hpS _ _ (h.typed_erase hB hT hI vars v hv)
  · exact hK.typed _ (by rw [erase_enc, erase_erase]) hp _ _ (hE vars' v' hv)

end
end Inox.Encoded
