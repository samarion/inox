/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorOutSize

@[expose] public section

/-!
# The properties of terms that the generator keeps

`rec_outSize` (`GeneratorOutSize.lean`) reads what `rec` gives back of a term case by case: the term itself, a fresh
symbol, what it gives back of a part of the term, the operation of the term of what it gives back of the operands, a
simple group of operands joined by `andC` or `orC`, `impliesC` of what it gives back of the operands of an implication,
or `andC` of what it gives back of the conjuncts of a quantifier. The same reading shows that `rec` keeps any property
`P` of terms that these constructions keep (`KeepOk`): `rec_keeps`, `Sites.Out.keeps`.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox.Fresh Sites

/-- **What a property `P` of terms needs for `rec` to keep it**: constants and Booleans have it, operands inherit it,
an operation of operands that `rec` made, each with it, has it, replacing the mark of a let variable by a constant
keeps it, `andC` and `orC` of a group of operands of a conjunction, a disjunction or an implication with it have it,
and so do `andOf` and `orOf` of all of them (the floor) and `impliesC` of operands with it, and `andC` of terms that
have it where the conjunct that `rec` reads out of the body of a quantifier with it has it. -/
structure KeepOk (o : Ops) (P : SmtTerm → Prop) : Prop where
  const : ∀ s T, P (.UConst s T)
  bool : ∀ b, P (.Boolean b)
  arg : ∀ t a, a ∈ argsOf t → P t → P a
  op : ∀ t as, o.special t = false → (∀ x y, t ≠ .and x y) → (∀ x y, t ≠ .or x y) → P t →
    List.Forall₂ (fun a a' => Sites.Run o a a' ∧ P a') (argsOf t) as → P (withArgsOf t as)
  repl : ∀ m s T k t, (letVarOf m).isSome = true → P t → P (replaceT m (.UConst s T) k t)
  andG : ∀ x y g, g.Sublist (andParts (.and x y)) → P (.and x y) → P (andC g)
  orG : ∀ x y g, g.Sublist (orParts (.or x y)) → P (.or x y) → P (orC g)
  impG : ∀ l r g, g.Sublist [.not l, r] → P (.imp l r) → P (orC g)
  andFloor : ∀ x y, P (.and x y) → P (andOf (andParts (.and x y)))
  orFloor : ∀ x y, P (.or x y) → P (orOf (orParts (.or x y)))
  impFloor : ∀ l r, P (.imp l r) → P (orOf [.not l, r])
  implies : ∀ l r l' r', P (.imp l r) → P l' → P r' → P (impliesC 1000 l' r')
  quant : ∀ e (mf : SmtTerm → Bool) (ys : List SmtTerm), isForall e = true → P e →
    List.Forall₂ (fun c y => P c → P y) (guardedConjs mf [] (andParts (forallVars e).2)) ys → P (andC ys)
  /-- the conjuncts that `rec` reads out of the body of a quantifier with `P` have it -/
  conj : ∀ e (mf : SmtTerm → Bool), isForall e = true → P e → ∀ c ∈ guardedConjs mf [] (andParts (forallVars e).2), P c

section
variable {o : Ops} {P : SmtTerm → Prop} (hP : KeepOk o P)
  (hfresh : ∀ n pfx T, ∃ d, o.fresh n pfx T = .UConst d T)
include hP hfresh

theorem ak_fresh {pfx : String} {T : SmtType} : AllOut (G.fresh o pfx T) P := fun s => by
  rw [run_fresh]; obtain ⟨d, hd⟩ := hfresh s.next pfx T; rw [hd]; exact hP.const _ _

theorem ak_floor {e : SmtTerm} {T : SmtType} (h : P e) : AllOut (G.floor o e T) P := by
  unfold G.floor
  refine ao_then fun _ => ?_
  split
  · exact ao_pure h
  · exact ak_fresh hP hfresh

omit hfresh in
theorem ak_recOp {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm}
    (hs : o.special e = false) (hA : ∀ x y, e ≠ .and x y) (hO : ∀ x y, e ≠ .or x y) (he : P e)
    (hr : ∀ a ∈ argsOf e, AllOut (r a) (fun a' => Sites.Run o a a' ∧ P a')) :
    AllOut (recOp o r p fs e) P := by
  unfold recOp mapArgsM
  refine ao_bind (Q := P) (ao_bind (ao_mapM hr) fun as has => ao_pure (P := P) (hP.op e as hs hA hO he has))
    fun res hres => ?_
  split
  · split
    · exact ao_pure hres
    · split
      · exact ao_then fun _ => ao_pure hres
      · exact ao_pure hres
  · exact ao_pure hres

omit hfresh in
theorem ak_recTruth {r : SmtTerm → G SmtTerm} {rq : SmtTerm → Option Bool → G SmtTerm} {p : SmtTerm}
    {fs : List SmtTerm} {e : SmtTerm} {pol : Option Bool}
    (hs : o.special e = false) (hA : ∀ x y, e ≠ .and x y) (hO : ∀ x y, e ≠ .or x y) (he : P e)
    (hr : ∀ a ∈ argsOf e, AllOut (r a) (fun a' => Sites.Run o a a' ∧ P a')) :
    AllOut (recTruth o r rq p fs e pol) P := by
  unfold recTruth
  refine ao_bind (ak_recOp hP hs hA hO he hr) fun call hc => ?_
  split
  · exact ao_pure hc
  · split
    · exact ao_then fun _ => ao_then fun _ => ao_pure hc
    · exact ao_then fun _ => ao_then fun _ => ao_pure hc
    · exact ao_then fun _ => ao_then fun _ => ao_then fun _ => ao_pure hc

theorem ak_recCons {r : SmtTerm → G SmtTerm} {p : SmtTerm} {fs : List SmtTerm} {e : SmtTerm} :
    AllOut (recCons o r p fs e) P := by
  unfold recCons
  refine ao_then fun res => ?_
  refine ao_bind (Q := P) (ak_fresh hP hfresh) fun v hv => ?_
  refine ao_then fun _ => ao_then fun _ => ao_then fun _ => ?_
  split
  · split
    · exact ao_pure hv
    · split
      · exact ao_then fun _ => ao_then fun _ => ao_pure hv
      · exact ao_pure hv
  · exact ao_pure hv

theorem ak_recAnd {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {x y : SmtTerm}
    (he : P (.and x y)) : AllOut (recAnd o n p fs (andParts (.and x y)) pol) P := by
  cases n with
  | zero => rw [recAnd]; exact ak_floor hP hfresh (hP.andFloor x y he)
  | succ n =>
    rw [recAnd]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs (andParts (.and x y)) conjunctsF).map andC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      exact ao_pure (hP.andG x y g (simpleGroups_sublist hg) he)
    · exact ao_bind (ak_fresh hP hfresh) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

theorem ak_recOr {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {x y : SmtTerm}
    (he : P (.or x y)) : AllOut (recOr o n p fs (orParts (.or x y)) pol) P := by
  cases n with
  | zero => rw [recOr]; exact ak_floor hP hfresh (hP.orFloor x y he)
  | succ n =>
    rw [recOr]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs (orParts (.or x y)) negatedF).map orC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      exact ao_pure (hP.orG x y g (simpleGroups_sublist hg) he)
    · exact ao_bind (ak_fresh hP hfresh) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

theorem ak_recOrImp {n : Nat} {p : SmtTerm} {fs : List SmtTerm} {pol : Option Bool} {l r : SmtTerm}
    (he : P (.imp l r)) : AllOut (recOr o n p fs [.not l, r] pol) P := by
  cases n with
  | zero => rw [recOr]; exact ak_floor hP hfresh (hP.impFloor l r he)
  | succ n =>
    rw [recOr]
    split
    · rename_i z hz
      have hz' : z ∈ (simpleGroups o fs [.not l, r] negatedF).map orC := by
        rw [hz]; exact List.mem_singleton_self z
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
      exact ao_pure (hP.impG l r g (simpleGroups_sublist hg) he)
    · exact ao_bind (ak_fresh hP hfresh) fun r hr => ao_then fun _ => ao_then fun _ => ao_pure hr

theorem ak_recForall (hlift : ∀ e, o.liftAsm e = ([], e)) {r : SmtTerm → SmtTerm → Option Bool → G SmtTerm}
    {p e : SmtTerm} {pol : Option Bool} (hf : isForall e = true) (he : P e)
    (hr : ∀ c pol', P c → AllOut (r p c pol') P) :
    AllOut (recForall o r p e pol) P := by
  unfold recForall
  rw [hlift]
  simp only [List.mapM_nil, pure_bind]
  generalize hfv : forallVars e = vb
  obtain ⟨vs, b'⟩ := vb
  dsimp only
  refine ao_bind (ao_mapM (R := fun ca y => P ca.1 → P y) fun ca hca => ?_) fun res hres => ao_pure ?_
  · obtain ⟨c, args⟩ := ca
    dsimp only
    split
    · exact fun s hc => hr c pol hc s
    · split
      · exact ao_then fun _ => ao_pure fun _ => hP.bool true
      · refine ao_bind (Q := P) (ak_fresh hP hfresh) fun i hi => ?_
        ao_rest (fun _ => hi)
      · refine ao_bind (Q := P) (ak_fresh hP hfresh) fun i hi => ?_
        ao_rest (fun _ => hi)
  · refine hP.quant e (fun e => o.partialFns && !o.pureE e) res hf he ?_
    rw [hfv]
    unfold forallConjuncts at hres
    exact List.forall₂_map_left_iff.mp hres

end

section
variable {o : Ops} (hO : Hyp o) {P : SmtTerm → Prop} (hP : KeepOk o P)
include hO hP

omit hP in
theorem ak_letBound {p re : SmtTerm} : AllOut (letBound o p re) (fun bd => ∃ s T, bd = .UConst s T) := by
  unfold letBound
  split
  · exact ao_pure ⟨_, _, rfl⟩
  · refine ao_bind (Q := fun lt => ∃ s T, lt = .UConst s T) (fun st => ?_) fun lt hlt =>
      ao_then fun _ => ao_then fun _ => ao_pure hlt
    rw [run_fresh]
    obtain ⟨d, hd⟩ := hO.freshSort st.next "lt" (o.sortOf re)
    exact ⟨d, _, hd⟩

/-- **`rec` keeps any property of terms that its constructions keep** (`KeepOk`). -/
theorem rec_keeps : ∀ n : Nat,
    (∀ p fs e pol, P e → AllOut (rec o n p fs e pol) P) ∧
    (∀ p fs ms b pol, P b → AllOut (recLets o n p fs ms b pol) P)
  | 0 => ⟨fun p fs e pol he => by rw [rec]; exact ak_floor hP hO.freshSort he,
      fun p fs ms b pol hb => by rw [recLets]; exact ak_floor hP hO.freshSort hb⟩
  | n + 1 => by
    obtain ⟨ihrec, ihlets⟩ := rec_keeps n
    have hfresh := hO.freshSort
    have harg : ∀ p fs pol (e : SmtTerm), P e → ∀ a ∈ argsOf e,
        AllOut (rec o n p fs a pol) (fun a' => Sites.Run o a a' ∧ P a') :=
      fun p fs pol _ hPe a ha s => ⟨⟨n, p, fs, pol, s, rfl⟩, ihrec p fs a pol (hP.arg _ a ha hPe) s⟩
    refine ⟨fun p fs e pol hPe => ?_, fun p fs ms b pol hPb => ?_⟩
    · unfold rec
      by_cases hs : o.special e = true
      · simp only [hs, ↓reduceIte]; exact ao_then fun _ => ao_pure hPe
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [Bool.not_eq_true] at hs
      cases hab : assumeOf e with
      | some cb =>
        obtain ⟨c, b⟩ := cb
        have hbe : b ∈ argsOf e := by
          unfold assumeOf at hab
          split at hab
          · cases hab; simp [argsOf]
          · cases hab
        have hB : AllOut (rec o n p fs b pol) P := ihrec p fs b pol (hP.arg _ b hbe hPe)
        dsimp only
        by_cases hm : mentions o.special 1000 c = true
        · simp only [hm, ↓reduceIte]; exact ao_then fun _ => ao_pure hPe
        · simp only [hm, Bool.false_eq_true, ↓reduceIte]
          split
          · ao_rest hB
          · split
            · ao_rest hB
            · ao_rest hB
      | none =>
      dsimp only
      cases hl : letOf e with
      | some mb =>
        obtain ⟨marks, b⟩ := mb
        unfold letOf at hl
        split at hl
        · rename_i c b' el
          split_ifs at hl
          cases hl
          exact ihlets p fs _ _ pol (hP.arg _ b (by simp [argsOf]) hPe)
        · cases hl
      | none =>
      dsimp only
      cases e
      all_goals dsimp only
      all_goals try (
        unfold recTail
        split
        · rename_i x hx; rw [hO.noQuotArg] at hx; cases hx
        · split
          · exact ak_recTruth hP hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) hPe (harg p fs none _ hPe)
          · split
            · exact ak_recCons hP hfresh
            · exact ak_recOp hP hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) hPe (harg p fs none _ hPe))
      case eq a b =>
        cases hq : o.quotEq (.eq a b)
        · dsimp only
          unfold recTail
          split
          · rename_i x hx; rw [hO.noQuotArg] at hx; cases hx
          · split
            · exact ak_recTruth hP hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) hPe (harg p fs none _ hPe)
            · split
              · exact ak_recCons hP hfresh
              · exact ak_recOp hP hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) hPe (harg p fs none _ hPe)
        · dsimp only
          refine ao_then fun _ => ao_then fun _ => ao_bind (Q := P) (ak_fresh hP hfresh) fun qe hqe => ?_
          ao_rest hqe
      case not x =>
        split
        · exact ak_recForall hP hfresh hO.noLift (by assumption) hPe fun c pol' hPc => ihrec p fs c pol' hPc
        · exact ao_bind (harg p fs _ (.not x) hPe x (by simp [argsOf])) fun x' hx' =>
          ao_pure (hP.op (.not x) [x'] hs (fun _ _ h => by cases h) (fun _ _ h => by cases h) hPe (.cons hx' .nil))
      case imp l r =>
        split
        · exact ak_recOrImp hP hfresh hPe
        · exact ao_bind (ihrec p fs l none (hP.arg _ l (by simp [argsOf]) hPe)) fun l' hl' =>
            ao_bind (ihrec p fs r none (hP.arg _ r (by simp [argsOf]) hPe))
            fun r' hr' => ao_pure (hP.implies l r l' r' hPe hl' hr')
      case and x y => exact ak_recAnd hP hfresh hPe
      case or x y => exact ak_recOr hP hfresh hPe
      case ite c t el =>
        split
        · exact ao_pure hPe
        · refine ao_then fun _ => ao_then fun _ => ao_bind (Q := P) (ak_fresh hP hfresh) fun r hr => ?_
          ao_rest hr
    · cases ms with
      | nil => rw [recLets]; exact ihrec p fs b pol hPb
      | cons m ms =>
        rw [recLets]
        split
        · exact ihlets p fs ms b pol hPb
        · rename_i x v hm
          refine ao_then fun re => ao_bind (ak_letBound hO) fun bd hbd => ?_
          obtain ⟨s, T, rfl⟩ := hbd
          exact ihlets p fs ms _ pol (hP.repl m s T 1000 b (by rw [hm]; rfl) hPb)

/-- **What the generator makes of a source keeps what the source has**, for a property of terms that its
constructions keep. -/
theorem Sites.Out.keeps {x c : SmtTerm} (hPx : P x) (h : Sites.Out o x c) : P c := by
  obtain ⟨n, p, fs, pol, st, -, rfl⟩ := h
  exact (rec_keeps hO hP n).1 p fs x pol hPx st

end

end Inox.Rules.Coverage.Gen
