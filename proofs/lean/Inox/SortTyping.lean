/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ElemTyping
import Inox.ArgTyping
import Inox.Mathlib.Forall2

/-!
# The values of sorts whose fields hold bags

The values of a sort at given type arguments, in an environment that resolves these to closed types,
are those that its constructors build of values of the types of their fields, where the type
parameters are these closed types (`sort_iff`). So their typing depends only on the closed types
(`fixed_sort`), and the values of the sort in the input relate to those of its encoding where those
of the types of the fields do (`sort_below`). This is of values below a size, as sorts are
recursive, and of sorts without invariants.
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

/-- The program defines the sort `s` with the type parameters `tps`, without an invariant. -/
def SortDef (Q : Program) (s : Id) (tps : List Id) : Prop :=
  match Q with
  | .Program _ _ ss _ _ _ => ∃ s3 eqf, lookup_sort ss s = .Ok (.Sort s3 tps none eqf)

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

/-- The types of the fields of the sort `s` at the type arguments `args`, without type parameters, are
those of which the typing of values below the size `n` is `Fixed`. -/
def FieldsFixed (O : Oracle) (Q : Program) (s : Id) (tps : List Id) (args : List Ty) (n : Nat) : Prop :=
  ∀ c ps, CtorDef Q c s ps → ∀ p ∈ ps, erase (paramTy p) = paramTy p ∧
    Fixed O Q (fieldAt tps args (paramTy p)) n

open Classical in
/-- The values of a sort without an invariant. -/
theorem sort_iff (hO : O.Sound) {s : Id} {tps : List Id} {args0 args : List Ty} {n : Nat}
    (hs : SortDef Q s tps) (hl : args0.length = tps.length) (hf : FieldsFixed O Q s tps args0 n)
    {tenv : List TypeBinding} (hr : O.resolve_all tenv args = args0) (vars : List Binding) {v : Value}
    (hv : sizeOf v < n + 1) :
    O.WF (.has_type Q (.Env tenv vars) v (.ADTType s args)) ∧
      (O.has_type Q (.Env tenv vars) v (.ADTType s args) = true ↔ ∃ c ps vs,
        v = .ADTV c (erase_all args0) vs ∧ CtorDef Q c s ps ∧ List.Forall₂ (fun v p =>
          O.has_type Q (.Env [] []) v (fieldAt tps args0 (paramTy p)) = true) vs ps) := by
  have hl' : args.length = tps.length := by
    rw [← hl, ← hr]
    clear hr
    induction args with
    | nil => rw [hO.resolve_all]
    | cons t ts ih => rw [hO.resolve_all]; simp [ih]
  cases v with
  | ADTV c tps' vs =>
    cases Q with
    | Program fs cs ss is eq ft =>
    obtain ⟨s3, eqf, hs⟩ := hs
    have det : ∀ ps, CtorDef (.Program fs cs ss is eq ft) c s ps → ∀ vars,
        ∃ β, O.Det (.params_have_types (.Program fs cs ss is eq ft)
          (.Env (bind_types tps args tenv) vars) vs ps) β ∧ (β = true ↔ List.Forall₂ (fun v p =>
          O.has_type (.Program fs cs ss is eq ft) (.Env [] []) v
            (fieldAt tps args0 (paramTy p)) = true) vs ps) := fun ps hc vars =>
      params_det (q := fun v F => O.has_type (.Program fs cs ss is eq ft) (.Env [] []) v
        (fieldAt tps args0 F)) vars fun p hp v hv' vars => by
          obtain ⟨he, hfx⟩ := hf c ps hc p hp
          have hs := List.sizeOf_lt_of_mem hv'
          exact hfx _ vars _ v (by simp at hv; omega) (by rw [resolve_bind hO hl' he, hr])
    have w : O.WF (.has_type (.Program fs cs ss is eq ft) (.Env tenv vars) (.ADTV c tps' vs)
        (.ADTType s args)) := by
      refine wf_adt fun c1 s2 fields s4 tparams inv' eqf' hc hs' hss _ => ?_
      rw [hs] at hs'
      cases hs'
      subst hss
      obtain ⟨β, d, _⟩ := det fields ⟨_, hc⟩ []
      exact ⟨β, d, fun _ f hf => by cases hf⟩
    refine ⟨w, ?_⟩
    rw [hO.has_type _ _ _ _ w]
    simp only [hs, env_types, hr]
    constructor
    · intro h
      split at h
      · next c1 s2 fields hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, and_true] at h
        obtain ⟨⟨rfl, rfl⟩, h⟩ := h
        obtain ⟨β, d, hb⟩ := det fields ⟨_, hc⟩ []
        exact ⟨_, _, _, rfl, ⟨_, hc⟩, hb.1 ((hO.det d).symm.trans h)⟩
      · cases h
    · rintro ⟨c, ps, vs, h, hc, h2⟩
      cases h
      obtain ⟨β, d, hb⟩ := det ps hc []
      obtain ⟨c1, hc⟩ := hc
      simp only [hc, decide_true, Bool.true_and, Bool.and_true]
      exact (hO.det d).trans (hb.2 h2)
  | _ =>
    refine ⟨by wf_leaf, ?_⟩
    rw [hO.has_type _ _ _ _ (by wf_leaf)]
    simp

/-- The typing of values of a sort depends only on what its type arguments resolve to, where that of
its fields does. -/
theorem fixed_sort (hO : O.Sound) {s : Id} {tps : List Id} {args : List Ty} {n : Nat}
    (hs : SortDef Q s tps) (hl : args.length = tps.length) (hf : FieldsFixed O Q s tps args n) :
    Fixed O Q (.ADTType s args) (n + 1) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hv hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next s' args' =>
    rw [hO.resolve] at hr
    simp only [Ty.ADTType.injEq] at hr
    obtain ⟨rfl, hr⟩ := hr
    have h := sort_iff hO hs hl hf hr vars hv
    exact ⟨h.1, Bool.eq_iff_iff.2 (h.2.trans
      (sort_iff hO hs hl hf (Inox.Bridge.resolve_all_empty hO _) [] hv).2.symm)⟩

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
program `P` as the encoding of the one of the program `Ps`, has no invariant, and the types and
kinds of its fields are of `field`. -/
structure SortEnc (Ps P : Program) (N : Names) (S : Sig) (field : Ty → Kind → Prop) (s : Id)
    (args : List Ty) (k : Kind) (tps : List Id) : Prop where
  len : args.length = tps.length
  noBag : noBags N args = true
  kind : k = .adt s ∨ ∃ κs, k = .app s κs
  sortS : SortDef Ps s tps
  sortP : SortDef P s tps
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

/-- The typing of the fields of a sort depends only on what the type arguments resolve to, where that
of the types of `field` does. -/
theorem SortEnc.fixed {O : Oracle} {Ps P : Program} {N : Names} {S : Sig} {field : Ty → Kind → Prop}
    {s : Id} {args : List Ty} {k : Kind} {tps : List Id} {n : Nat}
    (h : SortEnc Ps P N S field s args k tps)
    (hf : ∀ T k, field T k → Fixed O Ps T n ∧ Fixed O P (encTy N T) n) :
    FieldsFixed O Ps s tps args n ∧ FieldsFixed O P s tps (encTys N args) n := by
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
  · exact .adt h hr (.inl (by simp [encTys, erase_all]))
  · exact .app h hr (by rw [erase_all_enc]) (by rw [he]; exact hn)

/-- The values of a sort below a size, and those of its encoding, where the values of its fields
relate. -/
theorem sort_below (hO : O.Sound) {s : Id} {args : List Ty} {k : Kind} {tps : List Id} {n : Nat}
    {field : Ty → Kind → Prop} (h : SortEnc Ps P N S field s args k tps) (he : erase_all args = args)
    (hS : ∀ n, FieldsFixed O Ps s tps args n) (hP : ∀ n, FieldsFixed O P s tps (encTys N args) n)
    (hf : ∀ T k, field T k → TypedBelow O Ps P N R E T0 Ko S [] [] T (encTy N T) k n) :
    TypedBelow O Ps P N R E T0 Ko S [] [] (.ADTType s args) (.ADTType s (encTys N args)) k (n + 1) := by
  have hl' : (encTys N args).length = tps.length := by rw [encTys_length, h.len]
  have r0 := Inox.Bridge.resolve_all_empty hO
  have iS := fun vars v => sort_iff hO h.sortS h.len (hS (sizeOf v)) (r0 _) vars (Nat.lt_succ_self _)
  have iP := fun vars v => sort_iff hO h.sortP hl' (hP (sizeOf v)) (r0 _) vars (Nat.lt_succ_self _)
  have size : ∀ {c tps vs v}, v ∈ vs → sizeOf (Value.ADTV c tps vs) < n + 1 → sizeOf v < n := by
    intro c tps vs v hv hs
    have := List.sizeOf_lt_of_mem hv
    simp at hs
    omega
  refine ⟨fun vars v _ => (iS vars v).1, fun vars v _ => (iP vars v).1, fun vars vars' v hs hv => ?_,
    fun vars vars' v hs hv => ?_⟩
  · obtain ⟨c, ps, vs, rfl, hc, hvs⟩ := (iS vars v).2.1 hv
    obtain ⟨ks, hk, hks⟩ := h.fields c ps hc
    obtain ⟨vs', h1, h2⟩ := fields_exists
      (q := fun v p => O.has_type P (.Env [] []) v (encTy N (fieldAt tps args (paramTy p))) = true)
      (T := fun ks vs vs' => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (r := Rel O P N R E T0 Ko S) .tupleNil .tupleCons
      (hks.imp fun p k h v hv ht =>
        let ⟨v', h1, h2⟩ := (hf _ _ h).fwd [] [] v (size hv hs) ht
        ⟨v', hO.det h1, h2⟩) hvs
    refine ⟨_, hO.det_true (iP vars' _).1 ((iP vars' _).2.2 ⟨c, _, vs', rfl, h.ctorS c ps hc, ?_⟩),
      rel_ctor hk he h.noBag h2⟩
    exact (fields_enc (q := fun v T => O.has_type P (.Env [] []) v T = true) (h.erased c ps hc)).2 h1
  · obtain ⟨c, ps', vs, rfl, hc', hvs⟩ := (iP vars' v).2.1 hv
    obtain ⟨ps, hc⟩ := h.ctorP c ps' hc'
    obtain rfl := hc'.eq (h.ctorS c ps hc)
    obtain ⟨ks, hk, hks⟩ := h.fields c ps hc
    have hvs := (fields_enc (q := fun v T => O.has_type P (.Env [] []) v T = true)
      (h.erased c ps hc)).1 hvs
    obtain ⟨vs', h1, h2⟩ := fields_exists
      (q := fun v p => O.has_type Ps (.Env [] []) v (fieldAt tps args (paramTy p)) = true)
      (T := fun ks vs' vs => Rel O P N R E T0 Ko S (.tuple ks) (.TupleV vs) (.TupleV vs'))
      (r := fun k v' v => Rel O P N R E T0 Ko S k v v') .tupleNil .tupleCons
      (hks.imp fun p k h v hv ht =>
        let ⟨v', h1, h2⟩ := (hf _ _ h).back [] [] v (size hv hs) ht
        ⟨v', hO.det h1, h2⟩) hvs
    exact ⟨_, hO.det_true (iS vars _).1 ((iS vars _).2.2 ⟨c, _, vs', rfl, hc, h1⟩),
      rel_ctor hk he h.noBag h2⟩

end

end Inox.Encoded
