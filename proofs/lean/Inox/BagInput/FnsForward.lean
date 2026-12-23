-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.Functions
import Inox.BagInput.DeclaredChecks
import Inox.FnEncodes

/-!
# Every function of the input has an encoding that the encoded program admits

`fnsForward_of`: where the checks hold, each function of the input of a type of `C.fnKinds` has an
equivalent value that relates, at `sigOf C`, to a value that the encoded program admits
(`FnsForward`). It takes the two facts that the encoder gives of values: `Ann` for each value that
checks, and the hooks of `value_rel` for admissibility in the encoded program (`AdmHooks`), which is
the one place that reads `admissible`.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The encodings of values of the type `T` that check in the encoded program, under instances that
it accepts, chosen for the value, at the lambdas `L`, where `T` is of the sorts of the input (`QD`). -/
abbrev EncChk (O : Oracle) (R0 Re : InputRead) (N : Bags.Names) (L : List LambdaEntry) (T : Ty) (v' : Value) :
    Prop :=
  QD O Re.program L R0.sorts N T v'

/-- The hooks of `value_rel` for `EncChk`, under instances `gt` of the input. -/
abbrev AdmHooks (O : Oracle) (C : Coverage) (R0 Re : InputRead) (L : List LambdaEntry)
    (QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop)
    (gt : List Instance) : Prop :=
  QHooks O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
    (sigOf C) (K_of C) R0.funs R0.ctors R0.sorts R0.interps
    (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
    (if R0.total then .TotalFunctions else .PartialFunctions) gt (O.lambdas R0.program)
    (EncChk O R0 Re C.names L) QL

/-- A value of a declared type that checks in the encoded program under instances that it accepts is
admitted there. -/
theorem admissible_of_encChk {O : Oracle} {R0 Re : InputRead} {N : Bags.Names}
    {L : List LambdaEntry} {T : Ty} {v' : Value} (hd : declared_type R0.sorts (erase T) = true)
    (h : EncChk O R0 Re N L T v') : admissible O Re.program L (encTy N (erase T)) v' = true := by
  obtain ⟨gte, hg, -, hc⟩ := h hd
  unfold admissible
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  refine ⟨v', gte, Inox.Equivalent.eqv_refl v', hg, ?_⟩
  rwa [erase_enc, Inox.Semantics.erase_erase]

/-- What `fnsForward_of` takes of the types of functions of the coverage: they are types of
functions, of the kinds that `K_of C` gives them. The elements of bags of the type of a type
parameter are of the kind of its values. -/
def fnsForwardCheck (C : Coverage) : Bool :=
  (C.fnKinds.all fun p => (match p.1 with | .FunctionType _ _ => true | _ => false) && fnKindIn C p) &&
    C.elems.all fun p => match p.2 with
      | .TypeParameter a => kindEq (elemKindAt C.sig p.1) (.other a)
      | _ => true

/-- The types of functions of the coverage are of the sorts of the input. -/
def fnKindsDeclaredCheck (C : Coverage) (R0 : InputRead) : Bool :=
  C.fnKinds.all fun p => declared_type R0.sorts p.1

theorem fnTy_shape : ∀ {t : Ty}, (match t with | .FunctionType _ _ => true | _ => false) = true →
    ∃ ts u, t = .FunctionType ts u := by
  intro t h
  cases t <;> simp at h
  exact ⟨_, _, rfl⟩

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- The values of a type parameter relate to themselves, at the kind that `K_of C` gives it. -/
theorem rel_tparam (hel : elemsOk C.plain = true) (hfc : fnsForwardCheck C = true) (a : Id) (n : Int) :
    Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      ((K_of C).tparam a) (.GenericV a n) (.GenericV a n) := by
  show Rel O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
    (tparamKind C a) (.GenericV a n) (.GenericV a n)
  simp only [tparamKind]
  split
  · next i hx =>
    simp only [indexOf, Option.map_eq_some_iff] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hm := List.mem_of_find?_eq_some hp
    have hT : p.2 = .TypeParameter a :=
      tyEq_eq (by simpa using List.find?_some (p := fun p : Nat × Ty => tyEq p.2 (.TypeParameter a)) hp)
    simp only [fnsForwardCheck, Bool.and_eq_true, List.all_eq_true] at hfc
    have hk := hfc.2 p hm
    rw [hT] at hk
    simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
    have hi : p.1 < top C := by
      have := (hel.1 p hm).1
      simpa [top, Coverage.plain, CSig.noPreds] using this
    refine .elem _ _ _ ⟨1, ?_⟩
    simp only [stage, κOf_lt hi, kindEq_eq hk]
    exact .other a n
  · exact .other a n

theorem fnsForward_of (hO : O.Sound) (hTW : O.TypingWF R0.program) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hfc : fnsForwardCheck C = true)
    (hfd : fnKindsDeclaredCheck C R0 = true)
    {Ls : List LambdaEntry}
    {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}
    (hQ : ∀ gt, instances_ok R0.program gt gt = true → AdmHooks O C R0 Re Ls QL gt)
    (hC : ∀ gt, instances_ok R0.program gt gt = true → ∀ c s tps fts, ctor_sort R0.ctors c = some s →
      field_types R0.ctors R0.sorts s tps c = some fts →
      ((K_of C).gen s = false → ∃ fs, (sigOf C).ctors c = some (s, fs) ∧
        fs.map Prod.snd = kindsOf (K_of C) fts) ∧
      ((K_of C).gen s = true → ∃ fs, (sigOf C).pctors c = some (s, fs) ∧
        (substFields (kindsOf (K_of C) tps) fs).map Prod.snd = kindsOf (K_of C) fts))
    (hBK : ∀ t, (K_of C).elemOk t = true → BagKind (sigOf C) ((K_of C).bag (erase t)) (kindOf (K_of C) t))
    (ha : ∀ gt w T k, (T, k) ∈ C.fnKinds → erase T = T → instances_ok R0.program gt gt = true →
      value_checks O R0.program gt (O.lambdas R0.program) T w = true →
      Ann O Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
        (sigOf C) (K_of C) R0.funs R0.ctors R0.sorts R0.interps
        (if R0.extEq then .ExtensionalEquality else .NoFunctionEquality)
        (if R0.total then .TotalFunctions else .PartialFunctions) gt (O.lambdas R0.program)
        (EncChk O R0 Re C.names Ls) QL T w) :
    FnsForward O C R0 Re Ls := by
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO hTW.toAnswered hok h hi hc
  have hel : elemsOk C.plain = true := by
    simp only [coverCheck, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.2
  intro t k hm he f hf
  have hfk := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hfc).1 _ hm
  simp only [Bool.and_eq_true] at hfk
  obtain ⟨hft, hki⟩ := hfk
  have hdt : declared_type R0.sorts t = true := List.all_eq_true.1 hfd _ hm
  obtain ⟨ts, u, rfl⟩ := fnTy_shape hft
  have hk : kindOf (K_of C) (.FunctionType ts u) = k := by
    simp only [fnKindIn] at hki
    split at hki
    · rename_i k' hk'
      rw [← kindEq_eq hki]
      exact pkind_kind C _ _ hk'
    · cases hki
  obtain ⟨_, _, _, -, -, -, -, -, hadm⟩ := (Inox.Lowered.has_type_fn hO hTW).1 hf
  have hr : O.resolve (env_types (.Env [] [])) (.FunctionType ts u) = .FunctionType ts u :=
    Inox.Bridge.resolve_empty hO _
  rw [hr] at hadm
  simp only [admitted, Bool.and_eq_true] at hadm
  unfold admissible at hadm
  simp only [decide_eq_true_eq, Bool.and_eq_true] at hadm
  obtain ⟨w, gt, hew, hgt, hck⟩ := hadm.1
  rw [he] at hck
  obtain ⟨w', hrw, hq⟩ := value_rel (hC gt hgt) hBK hB.keyS hB.key hB.kindR hO
    (fun i v v' h => (hB.noClosure i v v' h).1) (rel_tparam hel hfc) (hQ gt hgt)
    (ha gt w _ _ hm (by rw [he]) hgt hck) hck
  refine ⟨w, w', hew, hk ▸ hrw, ?_⟩
  have := admissible_of_encChk (by rw [he]; exact hdt) hq
  simpa only [he] using this

end

end Inox.BagInput
