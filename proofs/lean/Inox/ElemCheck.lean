/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.EncodesCheck
import Inox.ArgTyping
import Inox.BagBase
import Inox.TypeFree

/-!
# The types of elements that quantifiers may range over: the check

`elemOfCheck` decides that a type is one of those over which quantifiers may range as types of
elements of bags (`Inox.Encoded.ElemOf`), given sorts whose fields may hold bags, which `sortsCheck`
decides.
-/

namespace Inox.Input

open Inox.Semantics Inox.Bags Inox.Encoded
open Inox.Typing (paramTy)

/-- The kind of the values of the elements `i`: that of the signature, or that of the integers, which
the values of type parameters are, where the signature knows them only as these elements. -/
def elemKindAt (S : CSig) (i : Nat) : Kind :=
  match S.sig.elemKind i with
  | .elem _ => .int
  | k => k

/-- Whether `T` is a type of elements that quantifiers may range over, whose values are of the kind `k`
(`Inox.Encoded.ElemOf`): a type parameter, whose values are integers, a type without bags, or a type of
bags, sets, maps or tuples of these, or one of the sorts `F` at type arguments, of a kind. The elements `i` of bags are of the type `T0 i`. -/
def elemOfCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty)
    (F : List (Id × List Ty × Kind)) : Nat → Ty → Kind → Bool
  | 0, _, _ => false
  | n + 1, T, k =>
    (pureCheck S [] T && tyEq (encTy N T) T &&
      Inox.Local.plainTy (fun _ => false) (fun _ => true) T && kindEq k (pureKind S.paramKind T)) ||
    (match T with
      | .ADTType s args => F.any fun e => e.1 == s && tysEq e.2.1 args && kindEq e.2.2 k
      | _ => false) ||
    match k with
    | .elem i => tyEq (T0 i) T && inhKind (elemKindAt S i) && elemOfCheck N S T0 F n T (elemKindAt S i)
    | .int => match T with
      | .TypeParameter _ => true
      | _ => false
    | .bag i => match T with
      | .BagType A => tyEq (T0 i) A && elemOfCheck N S T0 F n A (elemKindAt S i)
      | _ => false
    | .set k => match T with
      | .SetType A => foCheck S k && elemOfCheck N S T0 F n A k
      | _ => false
    | .map k k' => match T with
      | .MapType A B => foCheck S k && elemOfCheck N S T0 F n A k && elemOfCheck N S T0 F n B k'
      | _ => false
    | .tuple [] => match T with
      | .TupleType [] => true
      | _ => false
    | .tuple (k :: ks) => match T with
      | .TupleType (t :: ts) =>
        elemOfCheck N S T0 F n t k && elemOfCheck N S T0 F n (.TupleType ts) (.tuple ks)
      | _ => false
    | _ => false

/-- The kinds of the fields of the constructor `c` of the sort `s` in its values of the kind `k`
(`Inox.Encoded.CtorKind`). -/
def ctorKinds (S : CSig) (c s : Id) (args : List Ty) (k : Kind) : Option (List Kind) :=
  match k with
  | .adt s' => if s' == s && args.isEmpty then
      match S.ctors.lookup c with
      | some (s2, fs) => if s2 == s then some (fs.map Prod.snd) else none
      | none => none
    else none
  | .app s' ks => if s' == s then
      match S.pctors.lookup c with
      | some (s2, fs) => if s2 == s then some ((substFields ks fs).map Prod.snd) else none
      | none => none
    else none
  | _ => none

/-- The fields `ps` of a constructor of a sort are of types that quantifiers may range over, with values
of the kinds `ks`, where the type parameters `tps` are `args`. -/
def fieldsOk (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (F : List (Id × List Ty × Kind))
    (tps : List Id) (args : List Ty) : List Param → List Kind → Bool
  | [], [] => true
  | .Param _ T :: ps, k :: ks =>
    let T' := fieldAt tps args T
    tyEq (erase T) T && elemOfCheck N S T0 F 1000 T' k && tyEq (erase T') T' && noBag N T' &&
      fieldsOk N S T0 F tps args ps ks
  | _, _ => false

/-- Whether `k` is a kind of values of the sort `s`. -/
def kindOfSort (s : Id) : Kind → Bool
  | .adt s' | .app s' _ => s' == s
  | _ => false

/-- Whether `s` is one of the sorts `F` with type arguments. -/
def rangeOks (F : List (Id × List Ty × Kind)) (s : Id) : Bool :=
  F.any fun (s', args, _) => s' == s && !args.isEmpty

theorem rangeOks_sound {F : List (Id × List Ty × Kind)} {s : Id} (h : rangeOks F s = true) :
    sortsOks (fun _ => false) (fun s args k => (s, args, k) ∈ F) s = true := by
  obtain ⟨⟨s', args, k⟩, hm, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨rfl, ha⟩ := h
  simp only [sortsOks, Bool.false_or, decide_eq_true_eq]
  exact ⟨args, k, hm, ha⟩

/-- Whether the values of the sort `s` at `args` are of the kind `k`, where `sorts` defines the sorts
of the input and the fields may be of the sorts `F`. -/
def sortCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (F : List (Id × List Ty × Kind))
    (sorts : List (Id × List Id × List (Id × List Param))) : Id × List Ty × Kind → Bool
  | (s, args, k) => tysEq (erase_all args) args && noBags N args && kindOfSort s k &&
    Inox.Local.plainTys (rangeOks F) (fun _ => true) args &&
    match sorts.lookup s with
    | some (tps, ctors) => args.length == tps.length && ctors.all fun (c, ps) =>
        match ctorKinds S c s args k with
        | some ks => fieldsOk N S T0 F tps args ps ks
        | none => false
    | none => false

theorem elemOfCheck_sound {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} :
    ∀ (n : Nat) {T : Ty} {k : Kind}, elemOfCheck N S T0 F n T k = true →
      ElemOf S.sig N (fun _ => false) (fun s args k => (s, args, k) ∈ F) T0 (elemKindAt S) T k
  | 0, _, _, h => by simp [elemOfCheck] at h
  | n + 1, T, k, h => by
    unfold elemOfCheck at h
    rw [Bool.or_assoc, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      rw [kindEq_eq h.2]
      exact .pure (pureCheck_sound h.1.1.1) (tyEq_eq h.1.1.2) h.1.2
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · obtain ⟨⟨s', args', k'⟩, he, h⟩ := List.any_eq_true.1 h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        cases tysEq_eq h1
        cases kindEq_eq h2
        exact .sort he
      · cases h
    split at h
    · simp only [Bool.and_eq_true] at h
      cases tyEq_eq h.1.1
      exact .elem (elemOfCheck_sound n h.2) h.1.2
    · split at h
      · exact .tparam _
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        cases tyEq_eq h.1
        exact .bag (elemOfCheck_sound n h.2)
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .set (elemOfCheck_sound n h.2) (foCheck_sound h.1)
      · cases h
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .map (elemOfCheck_sound n h.1.2) (elemOfCheck_sound n h.2) (foCheck_sound h.1.1)
      · cases h
    · split at h
      · exact .tupleNil
      · cases h
    · split at h
      · rw [Bool.and_eq_true] at h
        exact .tupleCons (elemOfCheck_sound n h.1) (elemOfCheck_sound n h.2)
      · cases h
    · cases h

/-- The constructors of the sort `s` in the definitions `cs`. -/
def ctorsAt (cs : List Constructor) (s : Id) : List (Id × List Param) :=
  cs.filterMap fun | .Constructor c s' ps => if s' = s then some (c, ps) else none

theorem ctorsAt_of_lookup {c c1 s : Id} {ps : List Param} : ∀ {cs : List Constructor},
    lookup_ctor cs c = .Ok (.Constructor c1 s ps) → (c, ps) ∈ ctorsAt cs s
  | [], h => by simp [lookup_ctor] at h
  | .Constructor d s' ps' :: cs, h => by
    simp only [ctorsAt, List.filterMap_cons]
    by_cases hd : c = d
    · simp only [lookup_ctor, hd, dite_true, Result.Ok.injEq, Constructor.Constructor.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      simp [hd]
    · simp only [lookup_ctor, hd, dite_false] at h
      have := ctorsAt_of_lookup h
      simp only [ctorsAt] at this
      split
      · exact this
      · exact List.mem_cons_of_mem _ this

/-- Whether the program `P` defines the sort `s` as the encoding of that of `Ps`, with the same type
parameters, and both have the invariant `I`, if any. -/
def sortDefCheck (N : Inox.Bags.Names) (Ps P : Program) (I : Option Id) (s : Id) : Option (List Id × List (Id × List Param)) :=
  match Ps, P with
  | .Program _ cs ss _ _ _, .Program _ cs' ss' _ _ _ =>
    match lookup_sort ss s, lookup_sort ss' s with
    | .Ok (.Sort _ tps inv _), .Ok (.Sort _ tps' inv' _) =>
      let ctors := ctorsAt cs s
      if inv == I && inv' == I && tps' == tps &&
          (ctors.all fun (c, ps) => match lookup_ctor cs' c with
            | .Ok (.Constructor _ s' ps') => s' == s && paramsEq ps' (encParams N ps)
            | _ => false) &&
          ((ctorsAt cs' s).all fun (c, _) => match lookup_ctor cs c with
            | .Ok (.Constructor _ s' _) => s' == s
            | _ => false)
      then some (tps, ctors) else none
    | _, _ => none

theorem sortDefCheck_sound {N : Inox.Bags.Names} {Ps P : Program} {I : Option Id} {s : Id} {tps : List Id}
    {ctors : List (Id × List Param)} (h : sortDefCheck N Ps P I s = some (tps, ctors)) :
    SortDef Ps s tps I ∧ SortDef P s tps I ∧ (∀ c ps, CtorDef Ps c s ps → (c, ps) ∈ ctors) ∧
      (∀ c ps, CtorDef Ps c s ps → CtorDef P c s (encParams N ps)) ∧
      ∀ c ps, CtorDef P c s ps → ∃ ps', CtorDef Ps c s ps' := by
  cases Ps with | Program fs cs ss is eq ft =>
  cases P with | Program fs' cs' ss' is' eq' ft' =>
  simp only [sortDefCheck] at h
  split at h
  · next h1 h2 =>
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hc⟩, hc'⟩, rfl, rfl⟩ := h
    refine ⟨⟨_, _, h1⟩, ⟨_, _, h2⟩, fun c ps ⟨_, h⟩ => ctorsAt_of_lookup h, fun c ps ⟨_, h⟩ => ?_,
      fun c ps ⟨_, h⟩ => ?_⟩
    · have := hc _ (ctorsAt_of_lookup h)
      split at this
      · next h3 =>
        simp only [Bool.and_eq_true, beq_iff_eq] at this
        obtain ⟨rfl, this⟩ := this
        cases paramsEq_eq this
        exact ⟨_, h3⟩
      · cases this
    · have := hc' _ (ctorsAt_of_lookup h)
      split at this
      · next h3 =>
        simp only [beq_iff_eq] at this
        exact ⟨_, _, this ▸ h3⟩
      · cases this
  · cases h

theorem ctorKinds_sound {S : CSig} {c s : Id} {args : List Ty} {k : Kind} {ks : List Kind}
    (h : ctorKinds S c s args k = some ks) : CtorKind S.sig c s args k ks := by
  unfold ctorKinds at h
  split at h
  · split at h
    · next he =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at he
      obtain ⟨rfl, rfl⟩ := he
      split at h
      · next hl =>
        simp only [Option.ite_none_right_eq_some, beq_iff_eq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨rfl, rfl, _, hl, rfl⟩
      · cases h
    · cases h
  · split at h
    · next he =>
      simp only [beq_iff_eq] at he
      subst he
      split at h
      · next hl =>
        simp only [Option.ite_none_right_eq_some, beq_iff_eq, Option.some.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inr ⟨_, _, rfl, hl, rfl⟩
      · cases h
    · cases h
  · cases h

theorem fieldsOk_sound {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} {tps : List Id} {args : List Ty} :
    ∀ {ps : List Param} {ks : List Kind}, fieldsOk N S T0 F tps args ps ks = true →
      (∀ p ∈ ps, erase (paramTy p) = paramTy p) ∧ List.Forall₂ (fun p k =>
        ElemOf S.sig N (fun _ => false) (fun s args k => (s, args, k) ∈ F) T0 (elemKindAt S)
          (fieldAt tps args (paramTy p)) k ∧
        erase (fieldAt tps args (paramTy p)) = fieldAt tps args (paramTy p) ∧
        noBag N (fieldAt tps args (paramTy p)) = true) ps ks
  | [], [], _ => ⟨by simp, .nil⟩
  | .Param _ T :: ps, k :: ks, h => by
    simp only [fieldsOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨he, hr⟩ := fieldsOk_sound h5
    exact ⟨by simpa [paramTy] using ⟨tyEq_eq h1, he⟩,
      .cons ⟨elemOfCheck_sound _ h2, tyEq_eq h3, h4⟩ hr⟩
  | [], _ :: _, h => by simp [fieldsOk] at h
  | _ :: _, [], h => by simp [fieldsOk] at h

/-- Whether the truth of the invariant `g` depends only on what its type arguments resolve to. -/
def movesCheck (Q : Program) (g : Id) : Bool :=
  match Q with
  | .Program fs _ _ _ _ _ => (Inox.TypeFree.freeFuns Q (fs.length + 2) (g :: fs.map fun
      | .FunDef f _ _ _ _ _ => f)).contains g

theorem movesCheck_sound {O : Oracle} (hO : O.Sound) {Q : Program} {g : Id} (h : movesCheck Q g = true) :
    Inox.Local.InvMoves O Q g := by
  cases Q
  exact Inox.TypeFree.freeFuns_sound hO _ _ h

/-- The sorts `F` whose fields may hold bags are sorts that quantifiers may range over
(`Inox.Encoded.SortsOf`), where the programs define them (`sortDefCheck`) and their fields are of the
types of elements that quantifiers may range over (`sortCheck`). The invariants of those with type
arguments depend only on what these resolve to (`Inox.TypeFree.freeFuns`). -/
def rangesCheck (N : Inox.Bags.Names) (S : CSig) (T0 : Nat → Ty) (F : List (Id × List Ty × Kind))
    (Ps P : Program) : Bool :=
  F.all fun (s, args, k) => (args.isEmpty || match S.invs.lookup s with
      | some g => movesCheck Ps g && movesCheck P g
      | none => true) && match sortDefCheck N Ps P (S.invs.lookup s) s with
    | some d => sortCheck N S T0 F [(s, d)] (s, args, k)
    | none => false

theorem rangesCheck_sound {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} {Ps P : Program} (h : rangesCheck N S T0 F Ps P = true) :
    SortsOf Ps P S.sig N (fun _ => false) (fun s args k => (s, args, k) ∈ F) T0 (elemKindAt S) := by
  intro s args k hF
  have h := List.all_eq_true.1 h _ hF
  simp only [Bool.and_eq_true] at h
  replace h := h.2
  split at h
  · next d hd =>
    obtain ⟨tps, ctors⟩ := d
    obtain ⟨h1, h2, h3, h4, h5⟩ := sortDefCheck_sound hd
    simp only [sortCheck, List.lookup_cons, beq_self_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true] at h
    obtain ⟨⟨⟨⟨he, hn⟩, hk⟩, hp⟩, hl, hc⟩ := h
    have hc : ∀ c ps, CtorDef Ps c s ps → ∃ ks, ctorKinds S c s args k = some ks ∧
        fieldsOk N S T0 F tps args ps ks = true := fun c ps hd => by
      have := hc _ (h3 c ps hd)
      split at this
      · next ks hk => exact ⟨ks, hk, this⟩
      · cases this
    have hkind : k = .adt s ∨ ∃ κs, k = .app s κs := by
      unfold kindOfSort at hk
      split at hk
      · exact .inl (by rw [beq_iff_eq.1 hk])
      · exact .inr ⟨_, by rw [beq_iff_eq.1 hk]⟩
      · cases hk
    refine ⟨tysEq_eq he, plainTys_mono (fun s => rangeOks_sound) hp, tps, hl, hn, hkind, h1, h2, h4,
      h5, fun c ps hd => ?_, fun c ps hd => ?_⟩
    · obtain ⟨ks, -, hk⟩ := hc c ps hd
      exact (fieldsOk_sound hk).1
    · obtain ⟨ks, hk, hf⟩ := hc c ps hd
      exact ⟨ks, ctorKinds_sound hk, (fieldsOk_sound hf).2⟩
  · cases h

/-- The invariants of the sorts `F` with type arguments depend only on what these resolve to. -/
theorem rangesCheck_moves {N : Inox.Bags.Names} {S : CSig} {T0 : Nat → Ty}
    {F : List (Id × List Ty × Kind)} {Ps P : Program} (h : rangesCheck N S T0 F Ps P = true) {O : Oracle} (hO : O.Sound)
    (s : Id) (args : List Ty) (k : Kind) (g : Id) (hF : (s, args, k) ∈ F) (ha : args ≠ [])
    (hg : S.sig.invs s = some g) :
    Inox.Local.InvMoves O Ps g ∧ Inox.Local.InvMoves O P g := by
  have h := List.all_eq_true.1 h _ hF
  simp only [Bool.and_eq_true] at h
  replace hg : S.invs.lookup s = some g := hg
  simp only [List.isEmpty_iff, ha, hg, Bool.or_eq_true, Bool.and_eq_true, false_or] at h
  exact ⟨movesCheck_sound hO h.1.1, movesCheck_sound hO h.1.2⟩

end Inox.Input
