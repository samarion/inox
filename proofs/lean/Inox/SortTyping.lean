/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ElemTyping
import Inox.ArgTyping
import Inox.Mathlib.Forall2

/-!
# The values of sorts whose fields hold bags

The values of a sort at given type arguments, in an environment that resolves these to closed types,
are those that its constructors build of values of the types of their fields, where the type
parameters are these closed types, and of which the invariant holds, if the sort has one (`sort_iff`,
`sort_true`). So the values of the sort in the input relate to those of its encoding where those of the
types of the fields do and where the invariant and its encoding have the same truth (`sort_below`). This
is of values below a size, as sorts are recursive.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps Inox.Local

section
variable {O : Oracle} {Q : Program}

/-- The type `F` of a field, at the type arguments `args` for the type parameters `tps`. -/
def fieldAt (tps : List Id) (args : List Ty) (F : Ty) : Ty := tsubst (argS tps args) F

theorem erase_ne_refine : ∀ (t : Ty) {x : Id} {u : Ty} {p : Expr}, erase t ≠ .RefinementType x u p
  | .RefinementType _ t _, _, _, _ => by simpa only [erase] using erase_ne_refine t
  | .TypeParameter _, _, _, _ | .TupleType _, _, _, _ | .SetType _, _, _, _ | .BagType _, _, _, _
  | .MapType _ _, _, _, _ | .FunctionType _ _, _, _, _ | .ADTType _ _, _, _, _
  | .PiType _ _, _, _, _ | .SigmaType _ _, _, _, _ | .IntegerType, _, _, _ | .BooleanType, _, _, _
  | .UnitType, _, _, _ | .CharType, _, _, _ | .RealType, _, _, _ | .StringType, _, _, _
  | .BVType _ _, _, _, _ | .FPType _ _, _, _, _ | .RoundingModeType, _, _, _
  | .PropType, _, _, _ => by simp [erase]

/-- The type parameters that `bind_types` binds. -/
theorem lookup_bind (hO : O.Sound) {tenv : List TypeBinding} : ∀ {tps : List Id} {args : List Ty}
    (_ : args.length = tps.length) (a : Id),
    (lookup_type (bind_types tps args tenv) a = none ∧
      argS tps (O.resolve_all tenv args) a = none) ∨
    ∃ y t, lookup_type (bind_types tps args tenv) a = some (.TypeBinding y t tenv) ∧
      argS tps (O.resolve_all tenv args) a = some (O.resolve tenv t)
  | [], [], _, a => by simp [bind_types, lookup_type, argS]
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | x :: tps, t :: args, h, a => by
    rw [hO.resolve_all]
    simp only [bind_types, lookup_type, argS, List.zip_cons_cons, List.lookup]
    by_cases hx : a = x
    · simp only [hx, dite_true, beq_self_eq_true]
      exact .inr ⟨_, _, rfl, rfl⟩
    · simp only [hx, dite_false, beq_eq_false_iff_ne.2 hx]
      exact lookup_bind hO (by simpa using h) a

mutual
/-- The type of a field, in the environment of its sort. -/
theorem resolve_bind (hO : O.Sound) {tenv : List TypeBinding} {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) : ∀ {F : Ty}, erase F = F →
      O.resolve (bind_types tps args tenv) F = fieldAt tps (O.resolve_all tenv args) F
  | .TypeParameter a, _ => by
    rw [hO.resolve]
    unfold fieldAt tsubst
    rcases lookup_bind hO (tenv := tenv) hl a with ⟨h1, h2⟩ | ⟨y, t, h1, h2⟩ <;> simp only [h1, h2]
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq] at h
    rw [hO.resolve]
    simp only [resolve_all_bind hO hl h, fieldAt, tsubst]
  | .SetType u, h => by
    simp only [erase, Ty.SetType.injEq] at h
    have := resolve_bind hO (tenv := tenv) hl h
    rw [hO.resolve]
    simp only [this, fieldAt, tsubst]
  | .BagType u, h => by
    simp only [erase, Ty.BagType.injEq] at h
    have := resolve_bind hO (tenv := tenv) hl h
    rw [hO.resolve]
    simp only [this, fieldAt, tsubst]
  | .MapType u w, h => by
    simp only [erase, Ty.MapType.injEq] at h
    have h1 := resolve_bind hO (tenv := tenv) hl h.1
    have h2 := resolve_bind hO (tenv := tenv) hl h.2
    rw [hO.resolve]
    simp only [h1, h2, fieldAt, tsubst]
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq] at h
    have h1 := resolve_all_bind hO (tenv := tenv) hl h.1
    have h2 := resolve_bind hO (tenv := tenv) hl h.2
    rw [hO.resolve]
    simp only [h1, h2, fieldAt, tsubst]
  | .ADTType s ts, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at h
    have := resolve_all_bind hO (tenv := tenv) hl h
    rw [hO.resolve]
    simp only [this, fieldAt, tsubst]
  | .RefinementType _ _ _, h => absurd h (erase_ne_refine _)
  | .PiType _ _, h | .SigmaType _ _, h => by simp [erase] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    rw [hO.resolve]; simp only [fieldAt, tsubst]
theorem resolve_all_bind (hO : O.Sound) {tenv : List TypeBinding} {tps : List Id} {args : List Ty}
    (hl : args.length = tps.length) : ∀ {Fs : List Ty}, erase_all Fs = Fs →
      O.resolve_all (bind_types tps args tenv) Fs =
        tsubsts (argS tps (O.resolve_all tenv args)) Fs
  | [], _ => by rw [hO.resolve_all]; simp only [tsubsts]
  | F :: Fs, h => by
    simp only [erase_all, List.cons.injEq] at h
    have h1 := resolve_bind hO (tenv := tenv) hl h.1
    have h2 := resolve_all_bind hO (tenv := tenv) hl h.2
    rw [hO.resolve_all]
    simp only [h1, h2, fieldAt, tsubsts]
end

/-- The typing of the values of fields, whose types don't depend on the values of other fields. -/
theorem params_det {tenv : List TypeBinding} {q : Value → Ty → Bool} : ∀ {ps : List Param}
    {vs : List Value} (vars : List Binding), (∀ p ∈ ps, ∀ v ∈ vs, ∀ vars,
      O.Det (.has_type Q (.Env tenv vars) v (paramTy p)) (q v (paramTy p))) →
    ∃ β, O.Det (.params_have_types Q (.Env tenv vars) vs ps) β ∧
      (β = true ↔ List.Forall₂ (fun v p => q v (paramTy p) = true) vs ps)
  | [], [], _, _ => ⟨true, Oracle.Det.params_nil, by simp⟩
  | [], _ :: _, _, _ => ⟨false, Oracle.Det.leaf fun _ _ => rfl,
    (by cases ·), (by cases ·)⟩
  | _ :: _, [], _, _ => ⟨false, Oracle.Det.leaf fun _ _ => rfl,
    (by cases ·), (by cases ·)⟩
  | .Param x F :: ps, v :: vs, vars, h => by
    obtain ⟨β, hd, hb⟩ := params_det (ps := ps) (vs := vs) (.Binding x v :: vars)
      fun p hp w hw => h p (List.mem_cons_of_mem _ hp) w (List.mem_cons_of_mem _ hw)
    have h1 : O.Det (.has_type Q (.Env tenv vars) v F) (q v F) :=
      h (.Param x F) List.mem_cons_self v List.mem_cons_self vars
    refine ⟨q v F && β, ?_, by simp [hb, paramTy]⟩
    refine Oracle.Det.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, env_bind]
    rw [hqa _ _ h1, hqa _ _ hd]

/-- The program defines the sort `s` with the type parameters `tps` and the invariant `I`, if any. -/
def SortDef (Q : Program) (s : Id) (tps : List Id) (I : Option Id) : Prop :=
  match Q with
  | .Program _ _ ss _ _ _ => ∃ s3 eqf, lookup_sort ss s = .Ok (.Sort s3 tps I eqf)

/-- The program defines the constructor `c` of the sort `s` with the fields `ps`. -/
def CtorDef (Q : Program) (c s : Id) (ps : List Param) : Prop :=
  match Q with
  | .Program _ cs _ _ _ _ => ∃ c1, lookup_ctor cs c = .Ok (.Constructor c1 s ps)

theorem CtorDef.eq {c s : Id} {ps ps' : List Param} (h : CtorDef Q c s ps) (h' : CtorDef Q c s ps') :
    ps = ps' := by
  cases Q with
  | Program _ cs _ _ _ _ =>
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  rw [h] at h'
  cases h'
  rfl

/-- The typing at a type that an environment makes `T0` is determined as that at `T0`. -/
def Moves (O : Oracle) (Q : Program) (T0 : Ty) : Prop :=
  ∀ tenv vars T v β, O.resolve tenv T = T0 →
    (O.Det (.has_type Q (.Env tenv vars) v T) β ↔ O.Det (.has_type Q (.Env [] []) v T0) β)

theorem Moves.fixed (hO : O.Sound) {T : Ty} (h : Moves O Q T) {n : Nat}
    (hw : ∀ v, sizeOf v < n → O.WF (.has_type Q (.Env [] []) v T)) : Fixed O Q T n :=
  fun tenv vars _ v hv hr => (h tenv vars _ v _ hr).2 (hO.det_answer (hw v hv))

/-- The types of the fields of the sort `s` at the type arguments `args` have no refinements, and typings
at these types are determined as `Moves` says. -/
def FieldsMove (O : Oracle) (Q : Program) (s : Id) (tps : List Id) (args : List Ty) : Prop :=
  ∀ c ps, CtorDef Q c s ps → ∀ p ∈ ps, erase (paramTy p) = paramTy p ∧
    Moves O Q (fieldAt tps args (paramTy p))

/-- The typings of values below the size `n` at the types of the fields of the sort `s` are well-founded. -/
def FieldsWF (O : Oracle) (Q : Program) (s : Id) (tps : List Id) (args : List Ty) (n : Nat) : Prop :=
  ∀ c ps, CtorDef Q c s ps → ∀ p ∈ ps, ∀ v, sizeOf v < n →
    O.WF (.has_type Q (.Env [] []) v (fieldAt tps args (paramTy p)))

/-- The truth of the invariant `I`, if any, of the sort `s` at the type arguments `args` is well-founded on
the values below the size `n` whose fields are of their types. -/
def InvsWF (O : Oracle) (Q : Program) (s : Id) (tps : List Id) (args : List Ty) (I : Option Id) (n : Nat) :
    Prop :=
  ∀ g, I = some g → ∀ c ps vs, CtorDef Q c s ps → List.Forall₂ (fun v p =>
    O.Det (.has_type Q (.Env [] []) v (fieldAt tps args (paramTy p))) true) vs ps →
      sizeOf (Value.ADTV c (erase_all args) vs) < n →
        O.WF (.invariant_holds Q g args [] (.ADTV c (erase_all args) vs))

/-- A type of a field in the environment that binds the type arguments. -/
theorem resolve_field (hO : O.Sound) {tps : List Id} {args : List Ty} (hl : args.length = tps.length)
    {F : Ty} (he : erase F = F) : O.resolve (bind_types tps args []) F = fieldAt tps args F := by
  rw [resolve_bind hO hl he, Inox.Bridge.resolve_all_empty hO]

/-- A constructor of a sort gives a value of the sort, from values of its fields, where the invariant
holds. -/
theorem sort_true (hO : O.Sound) {s : Id} {tps : List Id} {args : List Ty} {I : Option Id}
    (hs : SortDef Q s tps I) (hl : args.length = tps.length) (hm : FieldsMove O Q s tps args) {c : Id}
    {ps : List Param} (hc : CtorDef Q c s ps) {vs : List Value} (hv : List.Forall₂ (fun v p =>
      O.Det (.has_type Q (.Env [] []) v (fieldAt tps args (paramTy p))) true) vs ps)
    (hi : ∀ g, I = some g → O.Det (.invariant_holds Q g args [] (.ADTV c (erase_all args) vs)) true)
    (vars : List Binding) :
    O.Det (.has_type Q (.Env [] vars) (.ADTV c (erase_all args) vs) (.ADTType s args)) true := by
  have d : ∀ vars, O.Det (.params_have_types Q (.Env (bind_types tps args []) vars) vs ps) true := by
    have hm := hm c ps hc
    clear hc hi
    induction hv with
    | nil => exact fun _ => .params_nil
    | @cons v p vs ps h _ ih =>
      obtain ⟨x, F⟩ := p
      obtain ⟨he, h1⟩ := hm _ List.mem_cons_self
      exact fun vars => .params_cons ((h1 _ _ _ _ _ (resolve_field hO hl he)).2 h)
        (ih (fun p hp => hm p (List.mem_cons_of_mem _ hp)) _)
  cases Q with
  | Program fs cs ss is eq ft =>
  obtain ⟨s3, eqf, hs⟩ := hs
  obtain ⟨c1, hc⟩ := hc
  refine Oracle.Det.step fun qa hqa => ?_
  have h1 := hqa _ _ (d [])
  simp only [Oracle.rhsWith, hs, hc, env_types, Inox.Bridge.resolve_all_empty hO, decide_true, Bool.true_and,
    h1]
  cases I with
  | none => rfl
  | some g => exact hqa _ _ (hi g rfl)

open Classical in
/-- The values of a sort. -/
theorem sort_iff (hO : O.Sound) {s : Id} {tps : List Id} {args : List Ty} {n : Nat} {I : Option Id}
    (hs : SortDef Q s tps I) (hl : args.length = tps.length) (hm : FieldsMove O Q s tps args)
    (hw : FieldsWF O Q s tps args n) (hi : InvsWF O Q s tps args I (n + 1)) (vars : List Binding) {v : Value}
    (hv : sizeOf v < n + 1) :
    O.WF (.has_type Q (.Env [] vars) v (.ADTType s args)) ∧
      (O.has_type Q (.Env [] vars) v (.ADTType s args) = true → ∃ c ps vs,
        v = .ADTV c (erase_all args) vs ∧ CtorDef Q c s ps ∧ List.Forall₂ (fun v p =>
          O.Det (.has_type Q (.Env [] []) v (fieldAt tps args (paramTy p))) true) vs ps ∧
        ∀ g, I = some g → O.invariant_holds Q g args [] v = true) := by
  have r0 := Inox.Bridge.resolve_all_empty hO
  cases v with
  | ADTV c tps' vs =>
    cases Q with
    | Program fs cs ss is eq ft =>
    obtain ⟨s3, eqf, hs⟩ := hs
    have wf : ∀ ps, CtorDef (.Program fs cs ss is eq ft) c s ps → ∀ p ∈ ps, ∀ v ∈ vs,
        O.WF (.has_type (.Program fs cs ss is eq ft) (.Env [] []) v (fieldAt tps args (paramTy p))) :=
      fun ps hc p hp v hv' => hw c ps hc p hp v (by
        have := List.sizeOf_lt_of_mem hv'
        simp at hv
        omega)
    have det : ∀ ps, CtorDef (.Program fs cs ss is eq ft) c s ps →
        ∃ β, O.Det (.params_have_types (.Program fs cs ss is eq ft)
          (.Env (bind_types tps args []) []) vs ps) β ∧ (β = true → List.Forall₂ (fun v p =>
          O.Det (.has_type (.Program fs cs ss is eq ft) (.Env [] []) v
            (fieldAt tps args (paramTy p))) true) vs ps) := fun ps hc => by
      obtain ⟨β, d, hb⟩ := params_det (q := fun v F => O.has_type (.Program fs cs ss is eq ft) (.Env [] []) v
        (fieldAt tps args F)) [] fun p hp v hv' vars =>
          ((hm c ps hc p hp).2 _ vars _ v _ (resolve_field hO hl (hm c ps hc p hp).1)).2
            (hO.det_answer (wf ps hc p hp v hv'))
      refine ⟨β, d, fun h => ?_⟩
      have h := hb.1 h
      replace wf := wf ps hc
      clear hb d hc hv
      induction h with
      | nil => exact .nil
      | @cons v p vs ps h _ ih =>
        exact .cons (hO.det_true (wf _ List.mem_cons_self v List.mem_cons_self) h)
          (ih fun p hp v hv => wf p (List.mem_cons_of_mem _ hp) v (List.mem_cons_of_mem _ hv))
    have w : O.WF (.has_type (.Program fs cs ss is eq ft) (.Env [] vars) (.ADTV c tps' vs)
        (.ADTType s args)) := by
      refine wf_adt fun c1 s2 fields s4 tparams inv' eqf' hc hs' hss htps => ?_
      rw [hs] at hs'
      cases hs'
      subst hss
      obtain ⟨β, d, hb⟩ := det fields ⟨_, hc⟩
      refine ⟨β, d, fun hβ g hg => ?_⟩
      rw [env_types, r0] at htps
      subst htps
      exact hi g hg _ _ _ ⟨_, hc⟩ (hb hβ) hv
    refine ⟨w, fun h => ?_⟩
    rw [hO.has_type _ _ _ _ w] at h
    simp only [hs, env_types, r0] at h
    split at h
    · next c1 s2 fields hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, rfl⟩, h, h3⟩ := h
      obtain ⟨β, d, hb⟩ := det fields ⟨_, hc⟩
      refine ⟨_, _, _, rfl, ⟨_, hc⟩, hb ((hO.det d).symm.trans h), fun g hg => ?_⟩
      subst hg
      exact h3
    · cases h
  | _ =>
    refine ⟨by wf_leaf, ?_⟩
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    simp

end

mutual
/-- The type of a field of the encoding of a sort, at the encodings of its type arguments. -/
theorem fieldAt_enc (N : Names) {tps : List Id} {args : List Ty} : ∀ {F : Ty}, erase F = F →
    fieldAt tps (encTys N args) (encTy N F) = encTy N (fieldAt tps args F)
  | .TypeParameter a, _ => by
    simp only [fieldAt, encTy, tsubst, argS]
    have : ∀ {tps : List Id} {args : List Ty}, (tps.zip (encTys N args)).lookup a =
        ((tps.zip args).lookup a).map (encTy N) := by
      intro tps
      induction tps with
      | nil => intro args; simp
      | cons x tps ih =>
        intro args
        cases args with
        | nil => simp [encTys]
        | cons t ts =>
          simp only [encTys, List.zip_cons_cons, List.lookup]
          split <;> simp [ih]
    rw [this]
    cases (tps.zip args).lookup a <;> simp [encTy]
  | .TupleType ts, h => by
    simp only [erase, Ty.TupleType.injEq] at h
    simp only [fieldAt, encTy, tsubst, fieldsAt_enc N h]
  | .SetType u, h => by
    simp only [erase, Ty.SetType.injEq] at h
    have := fieldAt_enc N (tps := tps) (args := args) h
    simp only [fieldAt] at this
    simp only [fieldAt, encTy, tsubst, this]
  | .BagType u, h => by
    simp only [erase, Ty.BagType.injEq] at h
    have := fieldAt_enc N (tps := tps) (args := args) h
    simp only [fieldAt] at this
    simp only [fieldAt, encTy, tsubst, tsubsts, this]
  | .MapType u w, h => by
    simp only [erase, Ty.MapType.injEq] at h
    have h1 := fieldAt_enc N (tps := tps) (args := args) h.1
    have h2 := fieldAt_enc N (tps := tps) (args := args) h.2
    simp only [fieldAt] at h1 h2
    simp only [fieldAt, encTy, tsubst, h1, h2]
  | .FunctionType ts u, h => by
    simp only [erase, Ty.FunctionType.injEq] at h
    have h2 := fieldAt_enc N (tps := tps) (args := args) h.2
    simp only [fieldAt] at h2
    simp only [fieldAt, encTy, tsubst, fieldsAt_enc N h.1, h2]
  | .ADTType s ts, h => by
    simp only [erase, Ty.ADTType.injEq, true_and] at h
    simp only [fieldAt, encTy, tsubst, fieldsAt_enc N h]
  | .RefinementType _ _ _, h => absurd h (erase_ne_refine _)
  | .PiType _ _, h | .SigmaType _ _, h => by simp [erase] at h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .BVType _ _, _ | .FPType _ _, _ | .RoundingModeType, _ | .PropType, _ => by
    simp only [fieldAt, encTy, tsubst]
theorem fieldsAt_enc (N : Names) {tps : List Id} {args : List Ty} : ∀ {Fs : List Ty},
    erase_all Fs = Fs → tsubsts (argS tps (encTys N args)) (encTys N Fs) =
      encTys N (tsubsts (argS tps args) Fs)
  | [], _ => by simp only [encTys, tsubsts]
  | F :: Fs, h => by
    simp only [erase_all, List.cons.injEq] at h
    have h1 := fieldAt_enc N (tps := tps) (args := args) h.1
    simp only [fieldAt] at h1
    simp only [encTys, tsubsts, h1, fieldsAt_enc N h.2]
end

/-- The values of the fields `ks` of the constructor `c` of the sort `s` make values of the kind `k`:
the kind of the sort, or of the sort at kinds for its type parameters. -/
def CtorKind (S : Sig) (c s : Id) (args : List Ty) (k : Kind) (ks : List Kind) : Prop :=
  (args = [] ∧ k = .adt s ∧ ∃ fs, S.ctors c = some (s, fs) ∧ fs.map Prod.snd = ks) ∨
  ∃ fs κs, k = .app s κs ∧ S.pctors c = some (s, fs) ∧ (substFields κs fs).map Prod.snd = ks

/-- The sort `s` at the type arguments `args`, whose values are of the kind `k`, is defined by the
program `P` as the encoding of the one of the program `Ps`, with the same invariant (`Sig.invs`), if any,
and the types and kinds of its fields are of `field`. -/
structure SortEnc (Ps P : Program) (N : Names) (S : Sig) (field : Ty → Kind → Prop) (s : Id)
    (args : List Ty) (k : Kind) (tps : List Id) : Prop where
  len : args.length = tps.length
  noBag : noBags N args = true
  kind : k = .adt s ∨ ∃ κs, k = .app s κs
  sortS : SortDef Ps s tps (S.invs s)
  sortP : SortDef P s tps (S.invs s)
  /-- The constructors of the sort in the input and those of its encoding. -/
  ctorS : ∀ c ps, CtorDef Ps c s ps → CtorDef P c s (encParams N ps)
  ctorP : ∀ c ps, CtorDef P c s ps → ∃ ps', CtorDef Ps c s ps'
  erased : ∀ c ps, CtorDef Ps c s ps → ∀ p ∈ ps, erase (paramTy p) = paramTy p
  fields : ∀ c ps, CtorDef Ps c s ps → ∃ ks, CtorKind S c s args k ks ∧
    List.Forall₂ (fun p k => field (fieldAt tps args (paramTy p)) k) ps ks

theorem mem_encParams {N : Names} : ∀ {ps : List Param} {p : Param}, p ∈ encParams N ps →
    ∃ q ∈ ps, paramTy p = encTy N (paramTy q)
  | [], _, h => by simp [encParams] at h
  | .Param x t :: ps, p, h => by
    simp only [encParams, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨q, hq, h⟩ := mem_encParams h
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

theorem encTys_length (N : Names) : ∀ ts : List Ty, (encTys N ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [encTys, encTys_length N ts]

theorem forall₂_mem {α β : Type} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ r xs ys → ∀ x ∈ xs, ∃ y, r x y
  | _ :: _, _ :: _, .cons h hr, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, h⟩
    · exact forall₂_mem hr x hx

/-- Typings at the types of the fields of a sort are determined as `Moves` says where those at the types of
`field` are. -/
theorem SortEnc.moves {O : Oracle} {Ps P : Program} {N : Names} {S : Sig} {field : Ty → Kind → Prop}
    {s : Id} {args : List Ty} {k : Kind} {tps : List Id} (h : SortEnc Ps P N S field s args k tps)
    (hf : ∀ T k, field T k → Moves O Ps T ∧ Moves O P (encTy N T)) :
    FieldsMove O Ps s tps args ∧ FieldsMove O P s tps (encTys N args) := by
  refine ⟨fun c ps hc p hp => ?_, fun c ps' hc' p' hp' => ?_⟩
  · obtain ⟨ks, -, hks⟩ := h.fields c ps hc
    obtain ⟨k, hk⟩ := forall₂_mem hks p hp
    exact ⟨h.erased c ps hc p hp, (hf _ _ hk).1⟩
  · obtain ⟨ps, hc⟩ := h.ctorP c ps' hc'
    obtain rfl := hc'.eq (h.ctorS c ps hc)
    obtain ⟨p, hp, e⟩ := mem_encParams hp'
    have he := h.erased c ps hc p hp
    obtain ⟨ks, -, hks⟩ := h.fields c ps hc
    obtain ⟨k, hk⟩ := forall₂_mem hks p hp
    rw [e, fieldAt_enc N he, erase_enc, he]
    exact ⟨rfl, (hf _ _ hk).2⟩

/-- Typings at the types of the fields of a sort are well-founded where those at the types of `field`
are. -/
theorem SortEnc.wf {O : Oracle} {Ps P : Program} {N : Names} {S : Sig} {field : Ty → Kind → Prop}
    {s : Id} {args : List Ty} {k : Kind} {tps : List Id} {n : Nat}
    (h : SortEnc Ps P N S field s args k tps)
    (hf : ∀ T k, field T k → ∀ v, sizeOf v < n → O.WF (.has_type Ps (.Env [] []) v T) ∧
      O.WF (.has_type P (.Env [] []) v (encTy N T))) :
    FieldsWF O Ps s tps args n ∧ FieldsWF O P s tps (encTys N args) n := by
  refine ⟨fun c ps hc p hp v hv => ?_, fun c ps' hc' p' hp' v hv => ?_⟩
  · obtain ⟨ks, -, hks⟩ := h.fields c ps hc
    obtain ⟨k, hk⟩ := forall₂_mem hks p hp
    exact (hf _ _ hk v hv).1
  · obtain ⟨ps, hc⟩ := h.ctorP c ps' hc'
    obtain rfl := hc'.eq (h.ctorS c ps hc)
    obtain ⟨p, hp, e⟩ := mem_encParams hp'
    obtain ⟨ks, -, hks⟩ := h.fields c ps hc
    obtain ⟨k, hk⟩ := forall₂_mem hks p hp
    rw [e, fieldAt_enc N (h.erased c ps hc p hp)]
    exact (hf _ _ hk v hv).2

/-- Values of the types of fields one by one, from those of others that they relate to. -/
theorem fields_exists {p q : Value → Param → Prop} {r : Kind → Value → Value → Prop}
    {T : List Kind → List Value → List Value → Prop} (nil : T [] [] [])
    (cons : ∀ {k ks v v' vs vs'}, r k v v' → T ks vs vs' → T (k :: ks) (v :: vs) (v' :: vs')) :
    ∀ {ps : List Param} {ks : List Kind} {vs : List Value},
      List.Forall₂ (fun f k => ∀ v ∈ vs, p v f → ∃ v', q v' f ∧ r k v v') ps ks →
      List.Forall₂ p vs ps → ∃ vs', List.Forall₂ q vs' ps ∧ T ks vs vs'
  | [], _, _, .nil, .nil => ⟨[], .nil, nil⟩
  | _ :: _, _, v :: _, .cons h hr, .cons hv hvs => by
    obtain ⟨v', h1, h2⟩ := h v List.mem_cons_self hv
    obtain ⟨vs', h3, h4⟩ := fields_exists nil cons
      (hr.imp fun _ _ h w hw => h w (List.mem_cons_of_mem _ hw)) hvs
    exact ⟨v' :: vs', .cons h1 h3, cons h2 h4⟩

/-- The values of the types of the fields of the encoding of a constructor. -/
theorem fields_enc {N : Names} {q : Value → Ty → Prop} {tps : List Id} {args : List Ty} :
    ∀ {ps : List Param} {vs : List Value}, (∀ p ∈ ps, erase (paramTy p) = paramTy p) →
      (List.Forall₂ (fun v p => q v (fieldAt tps (encTys N args) (paramTy p))) vs (encParams N ps) ↔
        List.Forall₂ (fun v p => q v (encTy N (fieldAt tps args (paramTy p)))) vs ps)
  | [], vs, _ => by simp [encParams]
  | .Param x F :: ps, [], _ => by simp [encParams]
  | .Param x F :: ps, v :: vs, h => by
    have h1 : erase F = F := h _ List.mem_cons_self
    have ih := fields_enc (N := N) (q := q) (tps := tps) (args := args) (vs := vs)
      fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [encParams, List.forall₂_cons, List.forall₂_cons, ih]
    simp only [paramTy, fieldAt_enc N h1]

section
variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}

/-- Values of the fields of a constructor that relate give values that do. -/
theorem rel_ctor {c s : Id} {args : List Ty} {k : Kind} {ks : List Kind} (h : CtorKind S c s args k ks)
    (he : erase_all args = args) (hn : noBags N args = true) {vs vs' : List Value}
    (hr : Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs')) :
    Rel O P N R E T0 Ko S k (.ADTV c (erase_all args) vs) (.ADTV c (erase_all (encTys N args)) vs') := by
  rcases h with ⟨rfl, rfl, fs, h, rfl⟩ | ⟨fs, κs, rfl, h, rfl⟩
  · exact .adt h hr (.inl (by simp only [encTys]))
  · exact .app h hr (by rw [erase_all_enc]) (by rw [he]; exact hn)

/-- The invariant of the sort `s` at the type arguments `args`, if it has one, has the same truth on a value
and on that of the encoding that it relates to, which is well-founded. -/
def InvAlike (O : Oracle) (Ps P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (s : Id) (args : List Ty)
    (k : Kind) : Prop :=
  ∀ g, S.invs s = some g → ∀ v v', Rel O P N R E T0 Ko S k v v' →
    O.WF (.invariant_holds Ps g args [] v) ∧ O.WF (.invariant_holds P g (encTys N args) [] v') ∧
      O.invariant_holds Ps g args [] v = O.invariant_holds P g (encTys N args) [] v'

/-- Values of the fields of a constructor in the input have values of its encoding that relate, and
conversely. -/
theorem fields_alike (hO : O.Sound) {s : Id} {args : List Ty} {k : Kind} {tps : List Id} {n : Nat}
    {field : Ty → Kind → Prop} (h : SortEnc Ps P N S field s args k tps) (he : erase_all args = args)
    (hf : ∀ T k, field T k → TypedBelow O Ps P N R E T0 Ko S [] [] T (encTy N T) k n) {c : Id}
    {ps : List Param} (hc : CtorDef Ps c s ps) {tys : List Ty} {vs : List Value}
    (hs : sizeOf (Value.ADTV c tys vs) < n + 1) :
    (List.Forall₂ (fun v p => O.Det (.has_type Ps (.Env [] []) v (fieldAt tps args (paramTy p))) true) vs ps →
      ∃ vs', List.Forall₂ (fun v p => O.Det (.has_type P (.Env [] []) v
          (fieldAt tps (encTys N args) (paramTy p))) true) vs' (encParams N ps) ∧
        Rel O P N R E T0 Ko S k (.ADTV c (erase_all args) vs) (.ADTV c (erase_all (encTys N args)) vs')) ∧
    (List.Forall₂ (fun v p => O.Det (.has_type P (.Env [] []) v
        (fieldAt tps (encTys N args) (paramTy p))) true) vs (encParams N ps) →
      ∃ vs', List.Forall₂ (fun v p => O.Det (.has_type Ps (.Env [] []) v
          (fieldAt tps args (paramTy p))) true) vs' ps ∧
        Rel O P N R E T0 Ko S k (.ADTV c (erase_all args) vs') (.ADTV c (erase_all (encTys N args)) vs)) := by
  have size : ∀ {v}, v ∈ vs → sizeOf v < n := by
    intro v hv
    have := List.sizeOf_lt_of_mem hv
    simp at hs
    omega
  obtain ⟨ks, hk, hks⟩ := h.fields c ps hc
  have enc := fun vs => fields_enc (N := N) (q := fun v T => O.Det (.has_type P (.Env [] []) v T) true)
    (tps := tps) (args := args) (vs := vs) (h.erased c ps hc)
  constructor
  · intro hvs
    obtain ⟨vs', h1, h2⟩ := fields_exists
      (q := fun v p => O.Det (.has_type P (.Env [] []) v (encTy N (fieldAt tps args (paramTy p)))) true)
      (T := fun ks vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (r := Rel O P N R E T0 Ko S) .tupleNil .tupleCons
      (hks.imp fun p k h v hv ht => (hf _ _ h).fwd [] [] v (size hv)
        (hO.det (q := .has_type Ps (.Env [] []) v _) ht)) hvs
    exact ⟨vs', (enc vs').2 h1, rel_ctor hk he h.noBag h2⟩
  · intro hvs
    obtain ⟨vs', h1, h2⟩ := fields_exists
      (q := fun v p => O.Det (.has_type Ps (.Env [] []) v (fieldAt tps args (paramTy p))) true)
      (T := fun ks vs' vs => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (r := fun k v' v => Rel O P N R E T0 Ko S k v v') .tupleNil .tupleCons
      (hks.imp fun p k h v hv ht => (hf _ _ h).back [] [] v (size hv)
        (hO.det (q := .has_type P (.Env [] []) v _) ht)) ((enc vs).1 hvs)
    exact ⟨vs', h1, rel_ctor hk he h.noBag h2⟩

/-- The values of a sort below a size, and those of its encoding, where the values of its fields
relate. -/
theorem sort_below (hO : O.Sound) {s : Id} {args : List Ty} {k : Kind} {tps : List Id} {n : Nat}
    {field : Ty → Kind → Prop} (h : SortEnc Ps P N S field s args k tps) (he : erase_all args = args)
    (hm : ∀ T k, field T k → Moves O Ps T ∧ Moves O P (encTy N T))
    (hI : InvAlike O Ps P N R E T0 Ko S s args k)
    (hf : ∀ T k, field T k → TypedBelow O Ps P N R E T0 Ko S [] [] T (encTy N T) k n) :
    TypedBelow O Ps P N R E T0 Ko S [] [] (.ADTType s args) (.ADTType s (encTys N args)) k (n + 1) := by
  have hl' : (encTys N args).length = tps.length := by rw [encTys_length, h.len]
  obtain ⟨mS, mP⟩ := h.moves hm
  obtain ⟨wS, wP⟩ := h.wf fun T k ht v hv => ⟨(hf T k ht).wfS [] v hv, (hf T k ht).wfP [] v hv⟩
  have jS : InvsWF O Ps s tps args (S.invs s) (n + 1) := fun g hg c ps vs hc hvs hs => by
    obtain ⟨_, _, h2⟩ := (fields_alike hO h he hf hc hs).1 hvs
    exact (hI g hg _ _ h2).1
  have jP : InvsWF O P s tps (encTys N args) (S.invs s) (n + 1) := fun g hg c ps' vs hc' hvs hs => by
    obtain ⟨ps, hc⟩ := h.ctorP c ps' hc'
    obtain rfl := hc'.eq (h.ctorS c ps hc)
    obtain ⟨_, _, h2⟩ := (fields_alike hO h he hf hc hs).2 hvs
    exact (hI g hg _ _ h2).2.1
  have iS := fun vars {v} hv => sort_iff (v := v) hO h.sortS h.len mS wS jS vars hv
  have iP := fun vars {v} hv => sort_iff (v := v) hO h.sortP hl' mP wP jP vars hv
  refine ⟨fun vars v hv => (iS vars hv).1, fun vars v hv => (iP vars hv).1, fun vars vars' v hs hv => ?_,
    fun vars vars' v hs hv => ?_⟩
  · obtain ⟨c, ps, vs, rfl, hc, hvs, hi⟩ := (iS vars hs).2 hv
    obtain ⟨vs', h1, h2⟩ := (fields_alike hO h he hf hc hs).1 hvs
    refine ⟨_, sort_true hO h.sortP hl' mP (h.ctorS c ps hc) h1 (fun g hg => ?_) vars', h2⟩
    obtain ⟨_, w, e⟩ := hI g hg _ _ h2
    exact hO.det_true w (e.symm.trans (hi g hg))
  · obtain ⟨c, ps', vs, rfl, hc', hvs, hi⟩ := (iP vars' hs).2 hv
    obtain ⟨ps, hc⟩ := h.ctorP c ps' hc'
    obtain rfl := hc'.eq (h.ctorS c ps hc)
    obtain ⟨vs', h1, h2⟩ := (fields_alike hO h he hf hc hs).2 hvs
    refine ⟨_, sort_true hO h.sortS h.len mS hc h1 (fun g hg => ?_) vars, h2⟩
    obtain ⟨w, _, e⟩ := hI g hg _ _ h2
    exact hO.det_true w (e.trans (hi g hg))

end

end Inox.Encoded
