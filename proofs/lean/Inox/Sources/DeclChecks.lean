/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Sources.ReadBackQ
import all Inox.Semantics

@[expose] public section

/-!
# The checks of the declarations accept those of the fragment

`sourceCheck` (`Inox/Source.lean`) checks that the datatypes (`dataCheck`), the signatures of the
functions (`sigCheck`) and the free variables of the query (`varsCheck`) are of the fragment. These
checks decide what the bridge asks of them (`DataOk`, `FoData`, `SigOk`): the kinds that the checks
compute exist exactly for the types of the bridge (`kind_of_fragTy`, the converse of
`fragTy_of_kind`), so each check accepts the declarations that the bridge asks for
(`dataCheck_of`, `sigCheck_of`, `varsCheck_of`). With the equations (`eqCheckP`) and the base
clauses and the query (`baseCheck_of` of `Inox/Sources/ReadBackQ.lean`), `sourceCheck` accepts
the certificate (`sourceCheck_of`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.deprecated false

namespace Inox.Bridge

open Inox.Semantics

variable [FunTyping] [FunCodes]

mutual
/-- A type without a datatype has all its datatypes in any list. -/
theorem foIn_of_flat {fo : List Id} : ∀ {T : Ty}, Flat T → FoIn fo T
  | .ADTType _ _, h => h.elim
  | .SetType A, h => foIn_of_flat (T := A) h
  | .MapType A B, h => ⟨foIn_of_flat (T := A) h.1, foIn_of_flat (T := B) h.2⟩
  | .TupleType Ts, h => foIns_of_flats (Ts := Ts) h
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .BVType _ _, _ | .StringType, _
  | .UnitType, _ | .CharType, _ | .FPType _ _, _ | .RoundingModeType, _ | .TypeParameter _, _
  | .BagType _, _ | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _
  | .SigmaType _ _, _ | .FunctionType _ _, _ => trivial
theorem foIns_of_flats {fo : List Id} : ∀ {Ts : List Ty}, Flats Ts → FoIns fo Ts
  | [], _ => trivial
  | _ :: _, h => ⟨foIn_of_flat h.1, foIns_of_flats h.2⟩
end

mutual
/-- The converse of `foInB_spec`. -/
theorem foInB_of {fo : List Id} : ∀ {T : Ty}, Fo T → FoIn fo T → foInB fo T = true
  | .FunctionType _ _, h, _ => h.elim
  | .ADTType s _, _, h => by simpa [foInB, FoIn] using h
  | .SetType A, h, h' => by simpa [foInB] using foInB_of (T := A) h h'
  | .MapType A B, h, h' => by
    simp only [foInB, foInB_of (T := A) h.1 h'.1, foInB_of (T := B) h.2 h'.2, Bool.and_self]
  | .TupleType Ts, h, h' => by simpa [foInB] using foInsB_of (Ts := Ts) h h'
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .BVType _ _, _, _
  | .StringType, _, _ | .UnitType, _, _ | .CharType, _, _ | .FPType _ _, _, _
  | .RoundingModeType, _, _ | .TypeParameter _, _, _ | .BagType _, _, _
  | .RefinementType _ _ _, _, _ | .PropType, _, _ | .PiType _ _, _, _
  | .SigmaType _ _, _, _ => by simp [foInB]
theorem foInsB_of {fo : List Id} : ∀ {Ts : List Ty}, Fos Ts → FoIns fo Ts → foInsB fo Ts = true
  | [], _, _ => rfl
  | _ :: _, h, h' => by simp only [foInsB, foInB_of h.1 h'.1, foInsB_of h.2 h'.2, Bool.and_self]
end

mutual
/-- The kind of a type without functions, whose datatypes are of `fo`, is one of `fo`. -/
theorem isFoD_of_kind {D : List Data} {fo : List Id} :
    ∀ (T : Ty) {k : K}, kind D T = some k → Fo T → FoIn fo T → k.isFoD fo = true
  | .IntegerType, k, h, _, _ | .BooleanType, k, h, _, _ | .RealType, k, h, _, _
  | .StringType, k, h, _, _ => by simp only [kind, Option.some.injEq] at h; subst h; rfl
  | .BVType s w, k, h, _, _ => by
    simp only [kind] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · cases h
  | .ADTType s [], k, h, _, h' => by
    simp only [kind] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simpa [K.isFoD, FoIn] using h'
    · cases h
  | .SetType A, k, h, hf, h' => by
    simp only [kind] at h
    split at h
    · rename_i a ha
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.isFoD]; exact isFoD_of_kind A ha hf h'
      · cases h
    · cases h
  | .MapType A B, k, h, hf, h' => by
    simp only [kind] at h
    split at h
    · rename_i a b ha hb
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.isFoD, isFoD_of_kind A ha hf.1 h'.1, isFoD_of_kind B hb hf.2 h'.2,
          Bool.and_self]
      · cases h
    · cases h
  | .TupleType Ts, k, h, hf, h' => by
    simp only [kind] at h
    split at h
    · rename_i ks hks
      split at h
      · simp only [Option.some.injEq] at h; subst h
        simp only [K.isFoD]; exact isFoD_of_kinds Ts hks hf h'
      · cases h
    · cases h
  | .FunctionType _ _, _, _, hf, _ => hf.elim
  | .ADTType _ (_ :: _), _, h, _, _ | .UnitType, _, h, _, _ | .CharType, _, h, _, _
  | .FPType _ _, _, h, _, _ | .RoundingModeType, _, h, _, _ | .TypeParameter _, _, h, _, _
  | .BagType _, _, h, _, _ | .RefinementType _ _ _, _, h, _, _ | .PropType, _, h, _, _
  | .PiType _ _, _, h, _, _ | .SigmaType _ _, _, h, _, _ => by simp [kind] at h
theorem isFoD_of_kinds {D : List Data} {fo : List Id} :
    ∀ (Ts : List Ty) {ks : K}, kinds D Ts = some ks → Fos Ts → FoIns fo Ts → ks.isFoD fo = true
  | [], ks, h, _, _ => by simp only [kinds, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, ks, h, hf, h' => by
    simp only [kinds] at h
    split at h
    · rename_i k ks' hk hks
      simp only [Option.some.injEq] at h; subst h
      simp only [K.isFoD, isFoD_of_kind T hk hf.1 h'.1, isFoD_of_kinds Ts hks hf.2 h'.2,
        Bool.and_self]
    · cases h
end

/-- The kind of a type that the semantics compares is one of `foNames`. -/
theorem isFoD_of_eqTy {D : List Data} {T : Ty} {k : K} (h : kind D T = some k) (he : EqTy D T) :
    k.isFoD (foNames D) = true := by
  rcases he with ⟨hf, hfl | ⟨_, hin⟩⟩
  · exact isFoD_of_kind T h hf (foIn_of_flat hfl)
  · exact isFoD_of_kind T h hf hin

mutual
/-- **The converse of `fragTy_of_kind`.** The types of the bridge have kinds. -/
theorem kind_of_fragTy {D : List Data} : ∀ (T : Ty), FragTy D T → (kind D T).isSome = true
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ => rfl
  | .BVType s w, h => by simp only [kind, show 0 < w from h, ↓reduceIte, Option.isSome_some]
  | .ADTType s [], h => by
    simp only [FragTy] at h
    simp only [kind, h, ↓reduceIte, Option.isSome_some]
  | .SetType A, h => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy A h.1)
    have hel : a.isElD (foNames D) = true := by
      rcases h.2 with he | hfn
      · cases a <;> first | rfl | (simp only [K.isElD]; exact isFoD_of_eqTy ha he)
      · cases A <;> simp only [IsFn] at hfn
        rename_i As B
        obtain ⟨ks, b, hks, hb, rfl⟩ : ∃ ks b, kinds D As = some ks ∧ kind D B = some b ∧
            a = .fn ks b := by
          simp only [kind] at ha
          split at ha
          · rename_i ks b hks hb
            simp only [Option.some.injEq] at ha
            exact ⟨ks, b, hks, hb, ha.symm⟩
          · cases ha
        rfl
    simp only [kind, ha, hel, ↓reduceIte, Option.isSome_some]
  | .MapType A B, h => by
    obtain ⟨hA, hB, hk, heA, heB, hfin⟩ := h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy A hA)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy B hB)
    have hc : (infSort (trT D A) = true ∨ (finKey (trT D A) = true ∧ simpleSort (trT D B) = true)) ∧
        a.isFoD (foNames D) = true ∧ b.isFoD (foNames D) = true ∧ finFreeD D A = true :=
      ⟨hk, isFoD_of_eqTy ha heA, isFoD_of_eqTy hb heB, hfin⟩
    simp only [kind, ha, hb]
    rw [if_pos hc]; rfl
  | .FunctionType As B, h => by
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (kinds_of_fragTys As h.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy B h.2)
    simp only [kind, hks, hb, Option.isSome_some]
  | .TupleType Ts, h => by
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (kinds_of_fragTys Ts h.1)
    simp only [kind, hks, h.2, ↓reduceIte, Option.isSome_some]
  | .ADTType _ (_ :: _), h | .UnitType, h | .CharType, h | .FPType _ _, h
  | .RoundingModeType, h | .TypeParameter _, h | .BagType _, h | .RefinementType _ _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => h.elim
theorem kinds_of_fragTys {D : List Data} : ∀ (Ts : List Ty), FragTys D Ts → (kinds D Ts).isSome = true
  | [], _ => rfl
  | T :: Ts, h => by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (kind_of_fragTy T h.1)
    obtain ⟨ks, hks⟩ := Option.isSome_iff_exists.mp (kinds_of_fragTys Ts h.2)
    simp only [kinds, hk, hks, Option.isSome_some]
end

/-- **The converse of `dataOk_of_check`.** -/
theorem dataCheck_of {D : List Data} (hD : DataOk D) (hF : FoData D) : dataCheck D = true := by
  simp only [dataCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine ⟨⟨⟨⟨hD.nodup, hD.ctors⟩, hD.sels⟩, fun d hd c hc f hf => ⟨kind_of_fragTy _
    (hD.fields d hd c hc f hf), ?_⟩⟩, fun d hd => ⟨⟨hD.resolved d hd, hD.wf d hd⟩, ?_⟩⟩
  · by_cases hn : (foNames D).contains d.name = true
    · have := hF d hd (List.contains_iff_mem.mp hn) c hc f hf
      exact Or.inr (foInB_of this.1 this.2)
    · exact Or.inl (by simpa using hn)
  · cases ht : d.tuple
    · exact Or.inl rfl
    · exact Or.inr (by simpa using hD.tuples d hd ht)

/-- **The converse of `sigOk_of_check`.** -/
theorem sigCheck_of {D : List Data} {S : List Sig} (h : SigOk D S) : sigCheck D S = true := by
  simp only [sigCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne, ne_eq]
  exact ⟨h.nodup, fun s hs => ⟨⟨kind_of_fragTy _ (h.ret s hs), h.pnodup s hs⟩,
    fun p hp => ⟨kind_of_fragTy _ (h.params s hs p hp), fun s' hs' => h.fresh s hs p hp s' hs'⟩⟩⟩

/-- `varsCheck` accepts variables of the types of the bridge named after no function. -/
theorem varsCheck_of {D : List Data} {S : List Sig} {Γ : List (Id × Ty)}
    (h : ∀ p ∈ Γ, FragTy D p.2 ∧ ∀ s ∈ S, p.1 ≠ s.name) : varsCheck D S Γ = true := by
  simp only [varsCheck, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq]
  exact fun p hp => ⟨kind_of_fragTy _ (h p hp).1, (h p hp).2⟩

/-- **The converse of `sourceCheck`**, up to the equations and the base clauses: where the
datatypes, the signatures and the free variables of the query are as the bridge asks, the equations
pass `eqCheckP` and the base clauses and the query `baseCheck` (`baseCheck_of`), `sourceCheck`
accepts the certificate. -/
theorem sourceCheck_of {r : TermSteps} (hD : DataOk (dataOf r)) (hF : FoData (dataOf r))
    (hS : SigOk (dataOf r) (sigsR r))
    (hE : ∀ e ∈ r.equations, eqCheckP (dataOf r) (sigsR r) e = true)
    (hV : ∀ p ∈ varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query,
      FragTy (dataOf r) p.2 ∧ ∀ s ∈ sigsR r, p.1 ≠ s.name)
    (hB : baseCheck r.tuples (appIds r) (dataOf r) (sigsR r)
      (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query) r.base r.query = true) :
    sourceCheck r = true := by
  simp only [sourceCheck, dataCheck_of hD hF, sigCheck_of hS, varsCheck_of hV, hB,
    List.all_eq_true.mpr hE, Bool.and_self]

end Inox.Bridge
