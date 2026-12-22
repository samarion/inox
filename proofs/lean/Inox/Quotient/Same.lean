/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Quotient.Ground
import Inox.Quotient.Stable

/-!
# The discipline doesn't hang on the closures that the oracle admits

The rules of a program and the relation of values that the discipline is defined by consult an
oracle for how types resolve, for the comparison of values, for the results of the equivalences,
and for which values are representations. Two oracles that agree on these relate the same values
(`related_same`). In a program whose quotients are of data and whose sorts have no invariant, the
representations are the same for all the oracles (`typedRep_same`), so some oracle admits exactly
the closures that obey its own discipline (`exists_exact`), with the laws of the equivalences asked
of one oracle only.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- Two oracles that resolve types, compare values and call functions alike, where no assumption is
consulted. They may answer questions differently. -/
structure SameData (O O' : Oracle) : Prop extends SameRest O O' where
  value_eq : O.value_eq = O'.value_eq
  call : ∀ P, call O P false = call O' P false

theorem SameData.symm {O O' : Oracle} (h : SameData O O') : SameData O' O :=
  { resolve := h.resolve.symm, resolve_all := h.resolve_all.symm, distinct := h.distinct.symm,
    value_eq := h.value_eq.symm, call := fun P => (h.call P).symm }

theorem call_admitting (a : Program → Ty → Value → Bool) (P : Program) :
    call (admitting a) P false = call Oracle.base P false := by
  rw [admitting, ← QEquiv.call_with_eq, ← call_baseAdmitting a, ← call_with_answer_eq]
  funext n f tps tenv vs
  exact call_with_congr' (fun h => Bool.noConfusion h) n f tps tenv vs

theorem distinct_same {O O' : Oracle} (h : O.set_contains = O'.set_contains)
    (P : Program) (n : Int) :
    ∀ xs, distinct_values O P n xs = distinct_values O' P n xs
  | [] => by simp only [distinct_values]
  | x :: xs => by simp only [distinct_values, h, distinct_same h P n xs]

theorem admitting_same (a a' : Program → Ty → Value → Bool) :
    SameData (admitting a) (admitting a') :=
  { resolve := rfl, resolve_all := rfl, value_eq := rfl
    distinct := by
      funext P n xs
      exact distinct_same (O := admitting a) (O' := admitting a') rfl P n xs
    call := fun P => by rw [call_admitting, call_admitting] }

section
variable {D : Rules} {O O' : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

theorem veq_same (h : SameData O O') : Veq O = Veq O' := by
  funext P a b r; simp only [Veq, h.value_eq]

theorem eqB_same (h : SameData O O') : eqB O = eqB O' := by
  funext P a b; unfold eqB; rw [veq_same h]

theorem hasS_mono (h : SameData O O') {S : Shape} {v : Value} (hs : HasS O P F Rep S v) :
    HasS O' P F Rep S v := by
  induction hs with
  | base h1 => exact .base h1
  | tuple h1 _ ih => exact .tuple h1 ih
  | set _ ih => exact .set ih
  | bag _ h2 ih => exact .bag ih (by rw [← h.value_eq]; exact h2)
  | map _ _ _ i1 i2 i3 => exact .map i1 i2 i3
  | adt h1 h2 h3 h4 _ ih => exact .adt h1 h2 h3 h4 ih
  | quot h1 h2 h3 => exact .quot h1 h2 h3

theorem hasS_same (h : SameData O O') : HasS O P F Rep = HasS O' P F Rep := by
  funext S v; exact propext ⟨hasS_mono h, hasS_mono h.symm⟩

theorem repR_same (h : SameData O O') : RepR O P Rep = RepR O' P Rep := by
  funext f θ x y; simp only [RepR, h.call]

theorem laws_same (h : SameData O O') (hL : Laws O P Rep) : Laws O' P Rep := by
  obtain ⟨h1, h2, h3, h4⟩ := hL
  simp only [h.call] at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

theorem sameTys_same (h : SameRest O O') : SameTys O = SameTys O' := by
  funext t t'; simp only [SameTys, h.resolve]

theorem rules_same (h : SameRest O O') (dc : Decls) : dc.rules P O = dc.rules P O' := by
  have e : dc.Has P O = dc.Has P O' := by
    funext l f t Ts U; simp only [Decls.Has, sameTys_same h]
  simp only [Decls.rules, e, h.resolve_all]

theorem pos_mono (hV : ∀ c θ xs, Valid O P c θ xs → Valid O' P c θ xs) {v : Value}
    (h : Pos O P v) : Pos O' P v := by
  induction h with
  | base h1 => exact .base h1
  | tuple _ ih => exact .tuple ih
  | set _ ih => exact .set ih
  | bag _ h2 ih => exact .bag ih h2
  | map _ _ _ i1 i2 i3 => exact .map i1 i2 i3
  | adt h1 _ ih => exact .adt (hV _ _ _ h1) ih
  | quot h1 => exact .quot h1

/-- The check reads no more of an oracle than how it resolves types. -/
theorem j_mono (h : O.resolve_all = O'.resolve_all) {tys : List TypeBinding}
    {Γ : List (Id × ST)} {e : Expr} {T : ST} (hj : J D O P tys Γ e T) : J D O' P tys Γ e T := by
  have ht : tag O = tag O' := by funext a b; simp only [tag, h]
  induction hj with
  | var h1 h2 => exact .var h1 h2
  | lit h1 => exact .lit h1
  | err  => exact .err 
  | let_ _ _ i1 i2 => exact .let_ i1 i2
  | ite _ _ _ i1 i2 i3 => exact .ite i1 i2 i3
  | assume _ _ i1 i2 => exact .assume i1 i2
  | and _ i1 => exact .and i1
  | or _ i1 => exact .or i1
  | implies _ _ i1 i2 => exact .implies i1 i2
  | op1 h1 _ i1 => exact .op1 h1 i1
  | op2 h1 _ _ i1 i2 => exact .op2 h1 i1 i2
  | op3 h1 _ _ _ i1 i2 i3 => exact .op3 h1 i1 i2 i3
  | fma _ _ _ _ i1 i2 i3 i4 => exact .fma i1 i2 i3 i4
  | eq _ _ i1 i2 => exact .eq i1 i2
  | tuple h1 _ i1 => exact .tuple h1 i1
  | proj _ h2 h3 i1 => exact .proj i1 h2 h3
  | tupS _ i1 => exact .tupS i1
  | tupU _ i1 => exact .tupU i1
  | ctor h1 h2 h3 h4 _ h6 h7 i1 =>
    rw [ht] at *; exact .ctor h1 h2 h3 h4 i1 h6 h7
  | adtW _ i1 => exact .adtW i1
  | isCtor _ i1 => exact .isCtor i1
  | field _ h2 i1 => exact .field i1 h2
  | adtS _ h2 i1 => exact .adtS i1 h2
  | adtU _ h2 i1 => exact .adtU i1 h2
  | abs h1 h2 _ h4 i1 =>
    rw [ht] at *; exact .abs h1 h2 i1 h4
  | ctorR h1 h2 _ h4 i1 =>
    rw [ht] at *; exact .ctorR h1 h2 i1 h4
  | same _ h2 i1 => exact .same i1 h2
  | sel _ h2 i1 => exact .sel i1 h2
  | read h1 _ h3 i1 => exact .read h1 i1 h3
  | lam h1 h2 _ i1 => exact .lam h1 h2 i1
  | app _ h2 _ i1 i2 => exact .app i1 h2 i2
  | call h1 h2 _ i1 => exact .call h1 h2 i1
  | uninterp h1 h2 _ i1 =>
    rw [ht] at *; exact .uninterp h1 h2 i1
  | setLit _ i1 => exact .setLit i1
  | setAdd _ _ i1 i2 => exact .setAdd i1 i2
  | setMem _ _ i1 i2 => exact .setMem i1 i2
  | setSub _ _ i1 i2 => exact .setSub i1 i2
  | setInter _ _ i1 i2 => exact .setInter i1 i2
  | setUnion _ _ i1 i2 => exact .setUnion i1 i2
  | setDiff _ _ i1 i2 => exact .setDiff i1 i2
  | bagLit _ _ i1 i2 => exact .bagLit i1 i2
  | bagAdd _ _ i1 i2 => exact .bagAdd i1 i2
  | bagMul _ _ i1 i2 => exact .bagMul i1 i2
  | bagInter _ _ i1 i2 => exact .bagInter i1 i2
  | bagUnion _ _ i1 i2 => exact .bagUnion i1 i2
  | bagDiff _ _ i1 i2 => exact .bagDiff i1 i2
  | mapLit _ _ _ i1 i2 i3 => exact .mapLit i1 i2 i3
  | mapGet _ _ i1 i2 => exact .mapGet i1 i2
  | mapPut _ _ _ i1 i2 i3 => exact .mapPut i1 i2 i3
  | mapMerge _ _ _ i1 i2 i3 => exact .mapMerge i1 i2 i3
  | mapS _ i1 => exact .mapS i1
  | mapU _ i1 => exact .mapU i1
  | all T h1 h2 _ i1 => exact .all T h1 h2 i1
  | any T h1 h2 _ i1 => exact .any T h1 h2 i1
  | pimp h1 h2 h3 _ _ i1 i2 => exact .pimp h1 h2 h3 i1 i2
  | pnot h1 h2 _ i1 => exact .pnot h1 h2 i1
  | peq h1 h2 h3 _ _ i1 i2 => exact .peq h1 h2 h3 i1 i2
  | pif h1 h2 h3 h4 _ _ _ i1 i2 i3 => exact .pif h1 h2 h3 h4 i1 i2 i3
  | ext h1 h2 _ _ i1 i2 => exact .ext h1 h2 i1 i2
  | forall_ h1 h2 h3 h4 _ i1 => exact .forall_ h1 h2 h3 h4 i1
  | passume h1 _ _ i1 i2 => exact .passume h1 i1 i2

theorem j_same (h : O.resolve_all = O'.resolve_all) : J D O P = J D O' P := by
  funext tys Γ e T; exact propext ⟨j_mono h, j_mono h.symm⟩

theorem r_mono {Te : List TypeBinding → List TypeBinding → Prop} (h : SameData O O')
    (hV : Valid O P = Valid O' P) {T : ST} {a b : Value} (hr : R D O P Rep Te T a b) :
    R D O' P Rep Te T a b := by
  have hp : Pos O P = Pos O' P := by
    funext v
    exact propext ⟨pos_mono fun c θ xs h => hV ▸ h, pos_mono fun c θ xs h => hV ▸ h⟩
  have hg : ∀ F, Good O P F Rep = Good O' P F Rep := fun F => by
    funext S v; simp only [Good, hasS_same h, hp]
  have ha : ∀ F, Alike O P F Rep = Alike O' P F Rep := fun F => by
    funext S v w; simp only [Alike, hg, veq_same h]
  induction hr with
  | sh h1 => exact .sh (ha _ ▸ h1)
  | tup h1 h2 _ ih => exact .tup h1 h2 ih
  | adt h1 h2 h3 h4 h5 _ h6 h7 ih => exact .adt h1 h2 h3 h4 h5 ih (hV ▸ h6) (hV ▸ h7)
  | raw h1 h2 h3 h4 h5 _ ih => exact .raw h1 h2 h3 h4 h5 ih
  | map l r h1 h2 _ _ _ _ i1 i2 i3 i4 =>
    exact .map l r (hg _ ▸ h1) (hg _ ▸ h2) i1 i2 i3
      (by rw [← hasS_same h, ← eqB_same h]; exact i4)
  | clo Γ τ h1 h2 h3 h4 h5 _ _ i1 i2 =>
    exact .clo Γ τ h1 (j_mono h.resolve_all h2) h3 h4 h5 i1 i2
  | prop Γ τ h2 h3 h4 h5 _ _ i1 i2 =>
    exact .prop Γ τ (j_mono h.resolve_all h2) h3 h4 h5 i1 i2
  | rep h1 => exact .rep (repR_same h ▸ h1)
  | both _ _ i1 i2 => exact .both i1 i2

/-- Two oracles that agree on the values and on which satisfy their invariants relate the same
values. -/
theorem related_same {Te : List TypeBinding → List TypeBinding → Prop} (h : SameData O O')
    (hV : Valid O P = Valid O' P) : R D O P Rep Te = R D O' P Rep Te := by
  funext T a b; exact propext ⟨r_mono h hV, r_mono h.symm hV.symm⟩

end

section
variable {E : Bool → Id → Bool} {P : Program}

/-- Where no sort has an invariant, the invariants hold. -/
theorem DataProgram.valid (h : DataProgram E P) (O : Oracle) (c : Id) (θ : List Ty)
    (xs : List Value) : Valid O P c θ xs :=
  .inv fun _ _ _ _ _ _ _ _ hs => nomatch h.noInv _ _ _ _ _ hs

/-- Where the quotients are of data and no sort has an invariant, some oracle admits exactly the
closures that obey its discipline, if the laws hold for one oracle. -/
theorem exists_exact {dc : Decls} (hf : dc.flat = true) (hP : DataProgram E P)
    (hC : SortsCmp E P) {a₀ : Program → Ty → Value → Bool} (h₀ : Admission P a₀)
    (hL : Laws (admitting a₀) P (TypedRep (CmpArgs E) (admitting a₀) P)) :
    ∃ O : Oracle, O.Sound ∧ (∃ P', O.TypingWF P') ∧ O.Respects ∧
      Laws O P (TypedRep (CmpArgs E) O P) ∧ ∀ T v, O.admits P T v = true ↔
        Disciplined E (dc.rules P O) O P (TypedRep (CmpArgs E) O P) (SameTys O) T v := by
  have rep : ∀ {a a'}, Admission P a → Admission P a' →
      TypedRep (CmpArgs E) (admitting a) P = TypedRep (CmpArgs E) (admitting a') P :=
    fun {a a'} h h' => by
      funext f θ x
      exact propext ⟨typedRep_same h.typingWF h.sound h'.typingWF
          (admitting_same a a').toSameRest hP hC,
        typedRep_same h'.typingWF h'.sound h.typingWF
          (admitting_same a' a).toSameRest hP hC⟩
  have laws : ∀ a, Admission P a → Laws (admitting a) P (TypedRep (CmpArgs E) (admitting a) P) :=
    fun a h => rep h₀ h ▸ laws_same (admitting_same a₀ a) hL
  obtain ⟨a, ha, h⟩ := exists_admits_iff (E := E) hf (C := fun _ => CmpArgs E) laws
    (fun a a' ha ha' T v hd => by
      have hs := admitting_same a a'
      have hV : Valid (admitting a) P = Valid (admitting a') P := by
        funext c θ xs; exact propext ⟨fun _ => hP.valid _ c θ xs, fun _ => hP.valid _ c θ xs⟩
      unfold DisciplinedWith Disciplined at hd ⊢
      dsimp only at hd ⊢
      rwa [rep ha ha', rules_same hs.toSameRest, sameTys_same hs.toSameRest,
        related_same hs hV] at hd)
  exact ⟨_, ha.sound, ⟨_, ha.typingWF⟩, ha.respects, laws a ha, h⟩

end

end Inox.Quotient
