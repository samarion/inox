/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.AnnBag
import Inox.BagInput.MergeTyped

/-!
# The merge of maps is a function of the input that encodes to itself

The interpretation of the function of merges, as a closure, is a value of the type `mergeFnTy` in the
input (`has_type_mergeFn`), and relates to itself (`rel_mergeFn`). The oracle of the encoded input, which
admits only the encodings of functions of the input at the types that quantifiers range over, then
admits it at this type too.
-/

namespace Inox.BagInput.MergeTyped

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

section
variable {O : Oracle} (hO : O.Sound) {P : Program}
include hO

open Classical in
/-- The merge of maps is of the type `mergeFnTy`, where the oracle admits it there. -/
theorem det_has_type_mergeFn {K V : Ty} (hK : keyTy K = true) (hV : keyTy V = true) {m a b : Id}
    (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b)
    (hadm : MergeAdm O P K V) :
    O.Det (.has_type P (.Env [] []) (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))
      (mergeFnTy K V)) true := by
  have hd : ∀ t ∈ [Ty.SetType K, .MapType K V, .MapType K V], dTy t = true := by
    simp [dTy, hK, hV]
  have ee : erase_all [Ty.SetType K, .MapType K V, .MapType K V] =
      [.SetType K, .MapType K V, .MapType K V] := by
    simp [erase, erase_all, erase_key hK, erase_key hV]
  have d1 : O.Det (.function_has_type P (.Env [] []) (.ClosureV (mergeParams K V m a b)
      (mergeBody m a b) (.Env [] [])) [.SetType K, .MapType K V, .MapType K V] (.MapType K V)) true :=
    Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith]
      refine decide_eq_true fun vs fuel r => ?_
      have e1 := hqa _ _ (det_haves hO (P := P) hd (vars := []) vs)
      simp only [env_vars, env_types, Bridge.resolve_empty hO, Bridge.resolve_all_empty hO, ee, erase,
        erase_key hK, erase_key hV, e1, havesOk_merge (m := m) (a := a) (b := b)]
      cases hp : paramsOk vs (mergeParams K V m a b)
      · simp
      obtain ⟨base, ks, kt1, vt1, xs, d1, kt2, vt2, ys, d2, rfl, h0, h1, h2⟩ := paramsOk_merge hp
      obtain ⟨hks, hxs⟩ := kinds_of_ok hK h0 h1
      obtain ⟨-, hys⟩ := kinds_of_ok hK h0 h2
      rw [apply_merge hO hma hmb hab hks hxs hys]
      by_cases hf : fuel ≤ 0
      · simp [hf]
      by_cases hr : r = .MapV kt2 vt2 (mergeD ks xs d1 ys) d2
      · subst hr
        have e3 := hqa _ _ (det_map hO (P := P) hK hV (vars := [])
          (.MapV kt2 vt2 (mergeD ks xs d1 ys) d2))
        simp [e3, mapOk_merge h0 h1 h2]
      · simp [hf, Ne.symm hr]
  have d2 : O.Det (.function_terminates P (.Env [] []) (.ClosureV (mergeParams K V m a b)
      (mergeBody m a b) (.Env [] [])) [.SetType K, .MapType K V, .MapType K V]) true :=
    Oracle.Det.step fun qa hqa => by
      have e := fun vs => hqa _ _ (det_haves hO (P := P) hd (vars := []) vs)
      obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
      cases ft
      · rfl
      simp only [Oracle.rhsWith]
      refine decide_eq_true fun vs => ?_
      rw [e vs, havesOk_merge (m := m) (a := a) (b := b)]
      cases hp : paramsOk vs (mergeParams K V m a b)
      · simp
      obtain ⟨base, ks, kt1, vt1, xs, d1, kt2, vt2, ys, d2, rfl, h0, h1, h2⟩ := paramsOk_merge hp
      obtain ⟨hks, hxs⟩ := kinds_of_ok hK h0 h1
      obtain ⟨-, hys⟩ := kinds_of_ok hK h0 h2
      simp only [Bool.not_true, Bool.false_or]
      exact decide_eq_true ⟨1, .MapV kt2 vt2 (mergeD ks xs d1 ys) d2,
        by simp [apply_merge hO (fuel := 1) hma hmb hab hks hxs hys]⟩
  refine Oracle.Det.step fun qa hqa => ?_
  have e1 := hqa _ _ d1
  have e2 := hqa _ _ d2
  have ec := hqa _ _ (det_congruent_merge hO (P := P) hK hV hma hmb hab)
  have eq : erase (mergeFnTy K V) = mergeFnTy K V := by
    simp only [mergeFnTy, erase, ee, erase_key hK, erase_key hV]
  have ea : admissible O P (O.lambdas P) (mergeFnTy K V)
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) = true := by
    have := admissible_merge (O := O) (s := K) (x := m) (y := m) (m0 := m) (a0 := m) (b0 := m)
      hK hV hma hmb hab P (O.lambdas P)
    simp only [admissible, erase_mergeTy hK hV, eq] at this ⊢
    exact this
  simp only [Oracle.rhsWith, mergeFnTy]
  simp only [env_types, Bridge.resolve_empty hO, admitted]
  rw [← mergeFnTy, eq, ea, hadm m a b hma hmb hab]
  simp only [e1, e2, ec, Bridge.resolve_all_empty hO, ee, Bool.and_true, Bool.or_true, decide_eq_true_eq]
  exact ee

end

/-- The types of keys and values of merges are their own encodings. -/
theorem encTy_key {N : Names} {t : Ty} (ht : keyTy t = true) : encTy N t = t := by
  cases t <;> simp_all [keyTy, encTy]

theorem noBag_key {N : Names} {t : Ty} (ht : keyTy t = true) : noBag N t = true := by
  cases t <;> simp_all [keyTy, noBag]

/-- The merge of maps relates to itself. -/
theorem rel_mergeFn {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
    {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig}
    {Te : Nat → Ty → Prop} (hT : TysAt O N Te T0 [] []) {K V : Ty} (hK : keyTy K = true)
    (hV : keyTy V = true) {m a b : Id} (hma : m ≠ a) (hmb : m ≠ b) (hab : a ≠ b) (hfl : S.flatFns = false)
    {kk kv : Kind}
    (hty : S.cmpArgs [.set kk, .map kk kv, .map kk kv] = true →
      ArgTy S N (fun i T => T = T0 i)
        (erase (O.resolve [] (.TupleType (param_types (mergeParams K V m a b)))))
        (.tuple [.set kk, .map kk kv, .map kk kv])) :
    Rel O P N R E T0 Ko S (.fn [.set kk, .map kk kv, .map kk kv] (.map kk kv))
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] []))
      (.ClosureV (mergeParams K V m a b) (mergeBody m a b) (.Env [] [])) := by
  have h1 : (a == m) = false := by simpa using hma.symm
  have h2 : (b == m) = false := by simpa using hmb.symm
  have h3 : (b == a) = false := by simpa using hab.symm
  refine .closure (Te := Te) (cb := true) (ub := false) (fun h => by simp [hfl] at h) (fun _ => rfl) [] (vs := []) (vs' := []) rfl hT
    ?_ .tupleNil rfl rfl ?_ ?_ hty
  · exact .mapMergeOp (.var _ _ (by simp [mergeParams, param_ids]))
      (.var _ _ (by simp [mergeParams, param_ids, List.lookup, h1]))
      (.var _ _ (by simp [mergeParams, param_ids, List.lookup, h2, h3]))
  · simp [mergeParams, encParams, encTy, encTy_key hK, encTy_key hV]
  · simp [mergeParams, noBagPs, noBag, noBag_key hK, noBag_key hV]

end Inox.BagInput.MergeTyped
