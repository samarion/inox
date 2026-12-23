/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagInput.Functions
import Inox.BagInput.LamsEncOf
import Inox.BagInput.MergeAdm
import Inox.BagInput.LamsSubstOf
import Inox.BagInput.InvFwd
import Inox.RefArgs
import Inox.FnEncDet
import Inox.DataResults

/-!
# Inputs with bags whose variables are functions

Where no quantifier of the input ranges over functions, and no function takes functions, a solution needs an
encoding of each function that it gives to a variable, and no more (`posTy_enc`): the encoded program may admit
every function, as the oracle of the input does. `solution_vars` gives a solution of the encoded input under an
oracle that admits what the given oracle does (`varOracle_typingWF`), so that the refutation of the encoded
input under the oracles that admit every function applies (`Inox.Certify.linkedWhy_sound`). Otherwise the
oracle admits only the encodings of the functions of the input at the types of functions of the coverage
(`exactFns`), as each function that a quantifier ranges over, or that a function takes, is to have a counterpart
in the input.

The coverage reads the types of the variables this way in `Coverage.varFns` (`varsCover`), where
its check accepts the constraints and the functions of the input without quantifiers over functions.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined Inox.BagInput.MergeTyped

/-- Whether a program has total functions. -/
def totalProg : Program → Bool
  | .Program _ _ _ _ _ .TotalFunctions => true
  | _ => false

theorem totalProg_sound {P0 : Program} (h : totalProg P0 = true) :
    Inox.AsmConverse.ftOf P0 = .TotalFunctions := by
  obtain ⟨_, _, _, _, _, ft⟩ := P0
  cases ft <;> simp_all [totalProg, Inox.AsmConverse.ftOf]

/-- Whether the type `t` of the kind `k` is of `PosTy`, with the types of functions of `G` and the sorts `F` at
type arguments, where the functions that functions take are of the types `X`, and kinds are of `argFo` for the
sorts `A`. -/
def posTyCheck (N : Names) (S : CSig) (T0 : Nat → Ty) (Te : Types) (own : List Nat) (A : Id → Bool)
    (X G : List (Ty × Kind)) (F : List (Id × List Ty × Kind)) : Ty → Kind → Bool
  | t, k =>
    (fnTyCheck N S T0 Te own X t k && argFo A k) ||
    match t, k with
    | .ADTType s args, k => F.any fun r => r.1 == s && tysEq r.2.1 args && kindEq r.2.2 k
    | .FunctionType ts u, .fn ks k =>
      (G.any fun p => tyEq p.1 (atTy T0 Te (.FunctionType ts u)) && kindEq p.2 (.fn ks k)) &&
        fnTyCheck N S T0 Te own X (.TupleType ts) (.tuple ks) && argFo A (.tuple ks) &&
        posTyCheck N S T0 Te own A X G F u k
    | .TupleType (t :: ts), .tuple (k :: ks) =>
      posTyCheck N S T0 Te own A X G F t k && posTyCheck N S T0 Te own A X G F (.TupleType ts) (.tuple ks)
    | .SetType t, .set k => noBag N t && posTyCheck N S T0 Te own A X G F t k
    | .MapType t u, .map kk kv => noBag N t && noBag N u && posTyCheck N S T0 Te own A X G F t kk &&
      posTyCheck N S T0 Te own A X G F u kv
    | _, _ => false
termination_by t => sizeOf t

theorem posTyCheck_sound {N : Names} {S : CSig} {T0 : Nat → Ty} {Te : Types} {own : List Nat} {A : Id → Bool}
    {X G : List (Ty × Kind)} {F : List (Id × List Ty × Kind)} {ok : Nat → Prop} (h : ∀ i ∈ own, ok i) :
    ∀ (n : Nat) {t : Ty} {k : Kind}, sizeOf t < n → posTyCheck N S T0 Te own A X G F t k = true →
      PosTy S.sig N (TeOf Te) (fun A => ∀ i, TeOf Te i A → ok i) (argFo A · = true)
        (fun t k => (atTy T0 Te t, k) ∈ X) (fun t k => (atTy T0 Te t, k) ∈ G) (fun s args k => (s, args, k) ∈ F) t k
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, t, k, hn, hc => by
    rw [posTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      exact .base (fnTyCheck_sound h _ (Nat.lt_succ_self _) hc.1) hc.2
    · split at hc
      · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨s', args', k'⟩, hm, ⟨rfl, ha⟩, hk⟩ := hc
        cases tysEq_eq ha
        cases kindEq_eq hk
        exact .sort hm
      · next ts u ks k =>
        simp only [Bool.and_eq_true, List.any_eq_true] at hc
        obtain ⟨⟨⟨⟨⟨t', k'⟩, hm, ht, hk⟩, h1⟩, h4⟩, h3⟩ := hc
        cases tyEq_eq ht
        cases kindEq_eq hk
        exact .fn hm (fnTyCheck_sound h _ (Nat.lt_succ_self _) h1) h4
          (posTyCheck_sound h n (by simp at hn; omega) h3)
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (posTyCheck_sound h n (by simp at hn; omega) hc.1)
          (posTyCheck_sound h n (by simp at hn ⊢; omega) hc.2)
      · simp only [Bool.and_eq_true] at hc
        exact .set (posTyCheck_sound h n (by simp at hn; omega) hc.2) hc.1
      · simp only [Bool.and_eq_true] at hc
        exact .map (posTyCheck_sound h n (by simp at hn; omega) hc.1.2)
          (posTyCheck_sound h n (by simp at hn; omega) hc.2) hc.1.1.1 hc.1.1.2
      · cases hc

/-- `PosTy` at a signature with more elements. -/
theorem _root_.Inox.Encoded.PosTy.move {S : Sig} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hE : S.Extends ek fa ta qt fu fl tot) {N : Names} {Te : Nat → Ty → Prop}
    {ok : Ty → Prop} {F : Kind → Prop} {X G : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    {t : Ty} {k : Kind} (h : PosTy S N Te ok F X G D t k) :
    PosTy (S.withElems ek fa ta qt fu fl tot) N Te ok F X G D t k := by
  induction h with
  | base h hF => exact .base (h.move hE) hF
  | sort h => exact .sort h
  | fn hg hts hF _ ih => exact .fn hg (hts.move hE) hF ih
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | set _ hn ih => exact .set ih hn
  | map _ _ hn hn' ih ihv => exact .map ih ihv hn hn'

/-- What an environment makes of a type of `PosTy`, from what it makes of the types of elements
(`atTy_eq`), where the types of the sorts of `D` have no type parameters. -/
theorem atTy_pos {O : Oracle} {N : Names} {Q : Nat → Bool} {T0 : Nat → Ty} {Te : Types}
    {tys tys' : List TypeBinding}
    (hO : O.Sound) (hr : ∀ p ∈ Te, tyEq p.2 p.2 = true) (hT : TysAt O N Q (TeOf Te) T0 tys tys') {S : Sig}
    {ok : Ty → Prop} {F : Kind → Prop} {X G : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop}
    (hD : ∀ s args k, D s args k → O.resolve tys (.ADTType s args) = .ADTType s args) {t : Ty} {k : Kind}
    (h : PosTy S N (TeOf Te) ok F X G D t k) (hx : erase (O.resolve tys t) = O.resolve tys t) :
    O.resolve tys t = atTy T0 Te t := by
  have e : ∀ ts, O.resolve tys (.TupleType ts) = .TupleType (O.resolve_all tys ts) := fun ts => by
    rw [hO.resolve]
  induction h with
  | base h _ => exact atTy_eq hO hr hT h hx
  | sort h =>
    rw [atTy]
    case _ => exact getD_eq hO hT hx (hD _ _ _ h)
    all_goals simp
  | @fn ts u _ _ _ hts _ _ ihu =>
    have hx' := hx
    rw [hO.resolve] at hx'
    simp only [erase, Ty.FunctionType.injEq] at hx'
    have h1 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.1]
    rw [atTy]
    refine getD_eq hO hT hx ?_
    rw [← atTy_eq hO hr hT hts h1, ← ihu hx'.2]
    rw [e, hO.resolve]
    rfl
  | @tupleCons t ts _ _ _ _ ih ihr =>
    have hx' := hx
    rw [e, hO.resolve_all] at hx'
    simp only [erase, erase_all, Ty.TupleType.injEq, List.cons.injEq] at hx'
    have h2 : erase (O.resolve tys (.TupleType ts)) = O.resolve tys (.TupleType ts) := by
      rw [e]; simp only [erase, hx'.2]
    rw [atTy]; exact getD_eq hO hT hx (by rw [consTy_eq hO, ih hx'.1, ihr h2])
  | @set t _ _ _ ih =>
    have e : O.resolve tys (.SetType t) = .SetType (O.resolve tys t) := by rw [hO.resolve]
    have hx1 := hx
    rw [e] at hx1
    simp only [erase, Ty.SetType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [e, ih hx1])
  | @map t u _ _ _ _ _ _ ih ihv =>
    have e : O.resolve tys (.MapType t u) = .MapType (O.resolve tys t) (O.resolve tys u) := by rw [hO.resolve]
    have hx1 := hx
    rw [e] at hx1
    simp only [erase, Ty.MapType.injEq] at hx1
    rw [atTy]; exact getD_eq hO hT hx (by rw [e, ih hx1.1, ihv hx1.2])

/-- Whether the type `t` of the kind `k` is of `PosTy`, with the types of functions of the coverage, the
sorts without functions of the coverage, and the sorts `F`, whose values hold functions. -/
def foPosTyCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (Te : Types) (t : Ty) (k : Kind) : Bool :=
  posTyCheck C.names C.sig (elemTy C.elems) Te C.own (foOf C.sig) (exactFns C) C.fnKinds F t k

/-- The sorts of the coverage whose fields hold functions in types of `foPosTyCheck` with these sorts, or in
types that refine such types (`DataSortsInv`). -/
def dataSorts (C : Coverage) (Ps P : Program) : List (Id × List Ty × Kind) :=
  keepAll (fun F => sortInvCheck C (fnRefs C Ps P) (foPosTyCheck C F C.elems) Ps P F) (C.fnSorts.length + 1)
    C.fnSorts

/-- Whether the types of elements `Te` are below the elements that the solution adds, and equal to
themselves. -/
def typesBelow (C : Coverage) (Te : Types) : Bool :=
  Te.all fun p => tyEq p.2 p.2 && decide (p.1 < top C)

/-- Whether the field `p` of a constructor, of the kind `f`, is of a type parameter of `tps` (`ParamField`). -/
def paramFieldCheck (tps : List Id) (p : Param) (f : Id × Kind) : Bool :=
  match Typing.paramTy p with
  | .TypeParameter a => tps.contains a && kindEq f.2 (.param (tps.idxOf a))
  | _ => false

theorem paramFieldCheck_sound {tps : List Id} {p : Param} {f : Id × Kind} (h : paramFieldCheck tps p f = true) :
    ParamField tps p f := by
  unfold paramFieldCheck at h
  split at h
  · next a ha =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨a, ha, h.1, kindEq_eq h.2⟩
  · cases h

/-- Whether the fields `ps` of a constructor, of the kinds `fs`, are of type parameters of `tps`. -/
def paramFieldsCheck (tps : List Id) : List Param → List (Id × Kind) → Bool
  | [], [] => true
  | p :: ps, f :: fs => paramFieldCheck tps p f && paramFieldsCheck tps ps fs
  | _, _ => false

theorem paramFieldsCheck_sound {tps : List Id} : ∀ {ps : List Param} {fs : List (Id × Kind)},
    paramFieldsCheck tps ps fs = true → List.Forall₂ (ParamField tps) ps fs
  | [], [], _ => .nil
  | p :: ps, f :: fs, h => by
    simp only [paramFieldsCheck, Bool.and_eq_true] at h
    exact .cons (paramFieldCheck_sound h.1) (paramFieldsCheck_sound h.2)
  | [], _ :: _, h | _ :: _, [], h => by simp [paramFieldsCheck] at h

/-- Whether the sort `s` of the signature has `n` type parameters, no invariant, and fields of its type
parameters (`ParamSort`). -/
def paramSortCheck (S : CSig) (s : Id) (n : Nat) : Bool :=
  match S.sorts.lookup s with
  | some (tps, ctors) => tps.length == n && (S.invs.lookup s).isNone && ctors.all fun (c, ps) =>
      match S.pctors.lookup c with
      | some (s', fs) => s' == s && paramFieldsCheck tps ps fs
      | none => false
  | none => false

theorem paramSortCheck_sound {S : CSig} {s : Id} {n : Nat} (h : paramSortCheck S s n = true) :
    ∃ tps, ParamSort S.sig s tps ∧ tps.length = n := by
  unfold paramSortCheck at h
  split at h
  · next tps ctors hs =>
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, List.all_eq_true] at h
    obtain ⟨⟨hn, hi⟩, hc⟩ := h
    refine ⟨tps, ⟨ctors, hs, hi, fun c ps hm => ?_⟩, hn⟩
    have h := hc (c, ps) hm
    simp only at h
    split at h
    · next s' fs hf =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨fs, hf, paramFieldsCheck_sound h⟩
    · cases h
  · cases h

mutual
/-- Whether the type `t` of the kind `k` is encoded as `t'`, as a parameter of functions whose type may have
refinements (`RefArg`), after the components `Γ` of a dependent tuple. -/
def refArgCheck (N : Names) (S : CSig) (Te : Types) (Γ : List (Id × Kind)) : Ty → Ty → Kind → Bool
  | t, t', k =>
    (tyEq (erase t) t && tyEq (encTy N t) t' &&
      match paramKindCheck N S Te t t' with | some k' => kindEq k' k | none => false) ||
    match t, t', k with
    | .RefinementType x t p, .RefinementType x' t' p', k =>
      x == x' && refArgCheck N S Te [] t t' k &&
        predCheck S Te Γ k x p p'
    | .TupleType [], .TupleType [], .tuple [] => true
    | .TupleType (t :: ts), .TupleType (t' :: ts'), .tuple (k :: ks) =>
      refArgCheck N S Te [] t t' k && refArgCheck N S Te [] (.TupleType ts) (.TupleType ts') (.tuple ks)
    | .BagType A, .ADTType s [A'], .bag i =>
      s == N.wbag && (refArgCheck N S Te [] A A' (.elem i) || refArgCheck N S Te [] A A' (S.sig.elemKind i)) &&
        Te.any fun p => p.1 == i && tyEq p.2 (erase A)
    | .SetType A, .SetType A', .set k => refArgCheck N S Te [] A A' k && foCheck S k && noBag N (erase A)
    | .MapType A B, .MapType A' B', .map kk kv =>
      refArgCheck N S Te [] A A' kk && refArgCheck N S Te [] B B' kv && foCheck S kk && noBag N (erase A) &&
        noBag N (erase B)
    | .SigmaType [] U, .SigmaType [] U', .tuple [k] => refArgCheck N S Te Γ U U' k
    | .SigmaType (.Param x A :: ps) U, .SigmaType (.Param x' A' :: ps') U', .tuple (k :: ks) =>
      x == x' && refArgCheck N S Te Γ A A' k &&
        refArgCheck N S Te ((x, k) :: Γ) (.SigmaType ps U) (.SigmaType ps' U') (.tuple ks)
    | .ADTType s args, .ADTType s' args', .app s'' ks =>
      s == s' && s == s'' && paramSortCheck S s args.length && args'.length == args.length &&
        ks.length == args.length && noBags N (erase_all args) && refArgsCheck N S Te args args' ks
    | _, _, _ => false
termination_by t => sizeOf t

/-- `refArgCheck` of type arguments, one by one. -/
def refArgsCheck (N : Names) (S : CSig) (Te : Types) : List Ty → List Ty → List Kind → Bool
  | A :: as, A' :: as', k :: ks => refArgCheck N S Te [] A A' k && refArgsCheck N S Te as as' ks
  | _, _, _ => true
termination_by as => sizeOf as
end

theorem refArgCheck_sound {N : Names} {S : CSig} {Te : Types} : ∀ (n : Nat) {Γ : List (Id × Kind)} {t t' : Ty}
    {k : Kind}, sizeOf t < n → refArgCheck N S Te Γ t t' k = true → RefArg S.sig N (TeOf Te) Γ t t' k
  | 0, _, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Γ, t, t', k, hn, h => by
    unfold refArgCheck at h
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      cases tyEq_eq h2
      split at h3
      · next hk => exact .base (tyEq_eq h1) (kindEq_eq h3 ▸ paramKindCheck_sound hk)
      · cases h3
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .refine (refArgCheck_sound n (by simp at hn; omega) h1) (predCheck_sound h2)
    · exact .tupleNil
    · simp only [Bool.and_eq_true] at h
      exact .tupleCons (refArgCheck_sound n (by simp at hn; omega) h.1)
        (refArgCheck_sound n (by simp at hn ⊢; omega) h.2)
    · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
      obtain ⟨⟨rfl, h1⟩, ⟨⟨j, T⟩, hm, hj, hT⟩⟩ := h
      cases hj
      cases tyEq_eq hT
      rcases h1 with h1 | h1
      · exact .bag (refArgCheck_sound n (by simp at hn; omega) h1) (.inl rfl) hm
      · exact .bag (refArgCheck_sound n (by simp at hn; omega) h1) (.inr rfl) hm
    · simp only [Bool.and_eq_true] at h
      exact .set (refArgCheck_sound n (by simp at hn; omega) h.1.1) (foCheck_sound h.1.2) h.2
    · simp only [Bool.and_eq_true] at h
      exact .map (refArgCheck_sound n (by simp at hn; omega) h.1.1.1.1)
        (refArgCheck_sound n (by simp at hn; omega) h.1.1.1.2) (foCheck_sound h.1.1.2) h.1.2 h.2
    · exact .sigmaLast (refArgCheck_sound n (by simp at hn; omega) h)
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      exact .sigmaCons (refArgCheck_sound n (by simp at hn; omega) h1)
        (refArgCheck_sound n (by simp at hn ⊢; omega) h2)
    · rename_i s args s' args' s'' ks _
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hs⟩, hl'⟩, hk⟩, hnb⟩, ha⟩ := h
      obtain ⟨tps, hs, hl⟩ := paramSortCheck_sound hs
      have hsz : ∀ A ∈ args, sizeOf A < n := fun A hA => by
        have := List.sizeOf_lt_of_mem hA
        simp at hn
        omega
      have args : ∀ {as as' : List Ty} {ks : List Kind}, (∀ A ∈ as, sizeOf A < n) →
          refArgsCheck N S Te as as' ks = true → ∀ (j : Nat) A A' k, as[j]? = some A → as'[j]? = some A' →
            ks[j]? = some k → RefArg S.sig N (TeOf Te) [] A A' k := by
        intro as
        induction as with
        | nil => intro _ _ _ _ j A; simp
        | cons B as ih =>
          intro as' ks hs h j A A' k h1 h2 h3
          cases as' with
          | nil => simp at h2
          | cons B' as' =>
          cases ks with
          | nil => simp at h3
          | cons k0 ks =>
          rw [refArgsCheck, Bool.and_eq_true] at h
          cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2 h3
            subst h1 h2 h3
            exact refArgCheck_sound n (hs _ List.mem_cons_self) h.1
          | succ j =>
            simp only [List.getElem?_cons_succ] at h1 h2 h3
            exact ih (fun A hA => hs A (List.mem_cons_of_mem _ hA)) h.2 j A A' k h1 h2 h3
      exact .sort hs hl.symm (hl'.trans hl.symm) (hk.trans hl.symm) hnb (args hsz ha)
    · cases h

/-- Whether the functions of the type `ts → u`, of parameters `ts'` in the encoding, are those of a type of
functions of the coverage once refinements are erased, and their parameters have none or refine those by
predicates of the coverage (`FnEnc`). -/
def fnEncCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (Te : Types) (ts ts' : List Ty) (u : Ty)
    (ks : List Kind) (k : Kind) : Bool :=
  C.fnKinds.any (fun p => tyEq p.1 (atTy (elemTy C.elems) Te (.FunctionType (erase_all ts) (erase u))) &&
      kindEq p.2 (.fn ks k)) &&
    fnTyCheck C.names C.sig (elemTy C.elems) Te C.own (exactFns C) (.TupleType (erase_all ts)) (.tuple ks) &&
    argFo (foOf C.sig) (.tuple ks) && foPosTyCheck C F Te (erase u) k &&
    (tysEq (erase_all ts) ts && tysEq (encTys C.names ts) ts' ||
      !C.sig.asms && refArgCheck C.names C.sig Te [] (.TupleType ts) (.TupleType ts') (.tuple ks))

/-- Whether the functions of the dependent type `ps → u`, of parameters `ps'` in the encoding, are those of a
type of functions of the coverage once refinements are erased, as `fnEncCheck` says of the types of the
parameters, where these have no refinements, the encoder keeps their names, and admits every function
(`PiEnc`). -/
def piEncCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (Te : Types) (ps ps' : List Param) (u : Ty)
    (ks : List Kind) (k : Kind) : Bool :=
  fnEncCheck C F Te (param_types ps) (param_types ps') u ks k && (exactFns C).isEmpty &&
    tysEq (erase_params ps) (param_types ps) && tysEq (erase_params ps') (param_types ps') &&
    param_ids ps' == param_ids ps

/-- Whether the type `t` of the kind `k` is encoded as `t'` and holds functions as `foPosTyCheck` says, with the
sorts `F`, once refinements are erased, where the predicates of these, which may mention the variables `Γ`, are
encoded (`RefTy`). The result of a dependent type of functions may mention its parameters. -/
def refTyCheck (C : Coverage) (F : List (Id × List Ty × Kind)) (Te : Types) :
    List (Id × Kind) → Ty → Ty → Kind → Bool
  | Γ, t, t', k =>
    (tyEq (erase t) t && tyEq (encTy C.names t) t' && foPosTyCheck C F Te t k) ||
    match t, t', k with
    | .RefinementType x t p, .RefinementType x' t' p', k =>
      x == x' && refTyCheck C F Te Γ t t' k && termsCheck C Te ((x, k) :: Γ) p p'
    | .FunctionType ts u, .FunctionType ts' u', .fn ks k =>
      fnEncCheck C F Te ts ts' u ks k && refTyCheck C F Te Γ u u' k
    | .PiType ps u, .PiType ps' u', .fn ks k =>
      piEncCheck C F Te ps ps' u ks k && refTyCheck C F Te ((param_ids ps).zip ks ++ Γ) u u' k
    | .TupleType (t :: ts), .TupleType (t' :: ts'), .tuple (k :: ks) =>
      refTyCheck C F Te Γ t t' k && refTyCheck C F Te Γ (.TupleType ts) (.TupleType ts') (.tuple ks)
    | _, _, _ => false
termination_by _ t => sizeOf t

theorem refTyCheck_sound {C : Coverage} {F : List (Id × List Ty × Kind)} {Te : Types} :
    ∀ (n : Nat) {Γ : List (Id × Kind)} {t t' : Ty} {k : Kind}, sizeOf t < n → refTyCheck C F Te Γ t t' k = true →
      RefTy C.names (fun t k => erase t = t ∧ foPosTyCheck C F Te t k = true)
        (fun Γ k x p p' => termsCheck C Te ((x, k) :: Γ) p p' = true)
        (fun ts ts' u ks k => fnEncCheck C F Te ts ts' u ks k = true)
        (fun ps ps' u ks k => piEncCheck C F Te ps ps' u ks k = true) Γ t t' k
  | 0, _, _, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Γ, t, t', k, hn, hc => by
    rw [refTyCheck.eq_def] at hc
    simp only [Bool.or_eq_true] at hc
    rcases hc with hc | hc
    · simp only [Bool.and_eq_true] at hc
      cases tyEq_eq hc.1.2
      exact .base ⟨tyEq_eq hc.1.1, hc.2⟩
    · split at hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, h1⟩, h2⟩ := hc
        exact .refine (refTyCheck_sound n (by simp at hn; omega) h1) h2
      · simp only [Bool.and_eq_true] at hc
        exact .fn hc.1 (refTyCheck_sound n (by simp at hn; omega) hc.2)
      · simp only [Bool.and_eq_true] at hc
        exact .pi hc.1 (refTyCheck_sound n (by simp at hn; omega) hc.2)
      · simp only [Bool.and_eq_true] at hc
        exact .tupleCons (refTyCheck_sound n (by simp at hn; omega) hc.1)
          (refTyCheck_sound n (by simp at hn ⊢; omega) hc.2)
      · cases hc

/-- Whether the types of the variables that hold functions are encoded, and hold functions as
`refTyCheck` says, with the sorts `F`. -/
def varFnsCheck (C : Coverage) (F : List (Id × List Ty × Kind)) : Bool :=
  C.varFns.all fun (Te, k, t, t') => typesBelow C Te && refTyCheck C F Te [] t t' k

/-- Whether the invariants of the sorts of the coverage whose fields hold functions, and the predicates that
refine the types of these fields, are encoded. -/
def varSortsCheck (C : Coverage) (Ps P : Program) : Bool :=
  C.fnSorts.isEmpty || typesBelow C C.elems && invsFwdCheck C && refsFwdCheck C (fnRefs C Ps P)

section
variable {O : Oracle} {L : BagLink} {C : Coverage} {R0 Re : InputRead}

/-- What `solution_vars` takes of the encoded program, besides the checks: evaluation keeps closures
admissible (`Keeps`), at the encodings of the types of functions of the variables. -/
structure VarKeeps (O : Oracle) (C : Coverage) (R0 Re : InputRead) (plain : Ty → Prop) : Prop where
  keeps : Keeps O Re.program plain
  plain : ∀ Te tys tys', TysAt O C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys' → ∀ t k,
    PosTy (sigOf C) C.names (TeOf Te) (fun A => ∀ i, TeOf Te i A →
      OwnedC O Re.program C.names (relAt O C R0 Re) (elemsAt C) i) (fun _ => True)
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C)
      (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) (fun s args k => (s, args, k) ∈ C.fnSorts)
      t k → erase t = t → plain (encTy C.names (O.resolve tys t))

/-- The sorts `F`, whose values hold functions, are sorts of the coverage at type arguments without type
parameters, whose values have encodings and are the same where these are. -/
def SortsPos (O : Oracle) (C : Coverage) (R0 Re : InputRead) (F : List (Id × List Ty × Kind)) : Prop :=
  ∀ s args k, (s, args, k) ∈ F → (s, args, k) ∈ C.fnSorts ∧
    (∀ tys, O.resolve tys (.ADTType s args) = .ADTType s args) ∧
    EncPos O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k ∧
    SameTy O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program) (elemsAt C)
      (sigOf C) (.ADTType s args) k

/-- The checks of the signature of a coverage that the functions of its variables take: functions of the
signature are total, the kinds of the type parameters of sorts have no functions, and, where bodies may
assume propositions, the input has total functions. -/
def varSigCheck (C : Coverage) (P0 : Program) : Bool :=
  C.sig.sig.totalFns && foKind (foOf C.sig) C.sig.paramKind && (!C.sig.asms || totalProg P0)

/-- `varOracle` admits the encodings of the functions of the types of `foPosTyCheck`, and these have
encodings, in environments of the types of elements. -/
theorem admitsFwd_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) {Te : Types}
    {tys tys' : List TypeBinding} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys') {S : Sig} {ok : Ty → Prop}
    {K : Kind → Prop} {X : Ty → Kind → Prop} {D : Id → List Ty → Kind → Prop} (hD : ∀ s args k, D s args k →
      (varOracle O C R0 Re Ls).resolve tys (.ADTType s args) = .ADTType s args)
    {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hpt : PosTy S C.names (TeOf Te) ok K X (fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds) D
      (.FunctionType ts u) (.fn ks k))
    (hg : (atTy (elemTy C.elems) Te (.FunctionType ts u), .fn ks k) ∈ C.fnKinds)
    (ee : erase ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) =
      (varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) :
    AdmitsFwd (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) (.fn ks k) := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  have hro := rel_oracle hs1 (P := Re.program) (N := C.names) (R := relAt O C R0 Re)
    (E := fun _ => veq O R0.program) (T0 := elemsAt C) (S := sigOf C)
  have had1 : ∀ t v, admitted (varOracle O C R0 Re Ls) R0.program t v = admitted O R0.program t v :=
    encOracle_admitted_Ps hO hTW hR hne
  have hty1 : ∀ env v t, (varOracle O C R0 Re Ls).has_type R0.program env v t = O.has_type R0.program env v t :=
    encOracle_has_type
  have ha := admissible_oracle hO.toSoundRest hO1.toSoundRest
  have hl : (varOracle O C R0 Re Ls).lambdas Re.program = Ls := encOracle_lambdas
  simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTe
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemTy C.elems) tys tys' :=
    ⟨fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.1 i T h,
      fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.1 i T h, hT.2.2.1,
      fun i T h hq => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.2.2 i T h hq⟩
  have er : (varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u) = atTy (elemTy C.elems) Te (.FunctionType ts u) :=
    atTy_pos hO1 (fun p hp => (hTe p hp).1) hT0 hD hpt ee
  refine ⟨fun f f' ha1 hf1 hr hc => ?_, fun f hf1 => ?_⟩
  · rw [hO1.resolve] at er ee ha1 hf1 hc ⊢
    rw [← er] at hg
    rw [hty1] at hf1
    rw [had1] at ha1
    rw [← hrel, ← hveq] at hr
    exact varOracle_adm hO hTW hR hTWF hok hne hg ee ha1 hf1 hr hc
  · rw [er] at hf1 ee ⊢
    rw [had1] at hf1
    obtain ⟨w, f', q, h1, h2⟩ := hf _ _ hg ee f (.inr hf1)
    rw [hro, hrel, hveq] at h1
    exact ⟨w, f', q, h1, by rw [← ha, hl]; exact h2⟩

/-- The functions of the encoded program are the encodings of those of the input, at the types of functions of the
coverage where `varOracle` admits only encodings. -/
def ExactAdmits (O : Oracle) (C : Coverage) (R0 Re : InputRead) (Ls : List LambdaEntry) : Prop :=
  exactFns C ≠ [] → ∀ t k, C.FnsAt (varOracle O C R0 Re Ls) (elemsAt C) (sigOf C) t k →
    Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k

/-- `varOracle` admits the encodings of the functions that the input admits at the types of functions of `exactFns`,
and no others. -/
theorem admitsEnc_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry}
    (hf : FnsForward O C R0 Re Ls) (hx : exactFns C ≠ []) {t : Ty} {k : Kind}
    (hfa : C.FnsAt (varOracle O C R0 Re Ls) (elemsAt C) (sigOf C) t k) :
    AdmitsEnc (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  obtain ⟨-, -, -, -, hki⟩ := sigOfCheck_sound hc
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO1 hT1 hok h hi hc
  have ex := (exactFns_or C).resolve_left hx
  have := C.admits hok hO hTW hR hne hB.erased (fun t k hm he f h => hf t k hm he f (.inl h))
    (fun i ⟨_, _, _, hm⟩ _ _ h => ⟨1, by
      simp only [stage]
      rw [κOf_lt (hki _ _ _ hm)]
      exact const_rel h⟩) (S := sigOf C) (L := Ls) (t := t) (k := k)
  rw [← hrel, ← hveq]
  unfold varOracle at hfa ⊢
  rw [ex] at hfa ⊢
  exact this hfa

/-- The functions of the encoded program are the encodings of those of the input (`ExactAdmits`), at the types of
functions of `exactFns` in environments of the types of elements. -/
theorem admitsExact_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hne : R0.program ≠ Re.program) {Ls : List LambdaEntry}
    (hEx : ExactAdmits O C R0 Re Ls) {Te : Types} {tys tys' : List TypeBinding} (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
    {ok : Ty → Prop} {X : Ty → Kind → Prop} {ts : List Ty} {u : Ty} {ks : List Kind} {k : Kind}
    (hft : FnsTy (sigOf C) C.names (TeOf Te) ok X (.FunctionType ts u) (.fn ks k))
    (hg : (atTy (elemTy C.elems) Te (.FunctionType ts u), .fn ks k) ∈ exactFns C)
    (hcmp : (sigOf C).cmpArgs ks = true → ArgTy (sigOf C) C.names (TeOf Te) (.TupleType ts) (.tuple ks))
    (he : erase (.FunctionType ts u) = .FunctionType ts u) :
    Admits (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
      ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) (.fn ks k) := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  obtain ⟨-, hB⟩ := coverCheck_sigOf hO1 hT1 hok h hi hc
  simp only [typesBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hTe
  have hT0 : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemTy C.elems) tys tys' :=
    ⟨fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.1 i T h,
      fun i T h => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.1 i T h, hT.2.2.1,
      fun i T h hq => elemsAt_lt (hTe (i, T) h).2 ▸ hT.2.2.2 i T h hq⟩
  have ee := fnTy_erase hB.toBaseCore hT hft he
  have hx : exactFns C ≠ [] := fun e => by rw [e] at hg; cases hg
  have hfa : C.FnsAt (varOracle O C R0 Re Ls) (elemsAt C) (sigOf C)
      ((varOracle O C R0 Re Ls).resolve tys (.FunctionType ts u)) (.fn ks k) :=
    ⟨by rw [atTy_eq hO1 (fun p hp => (hTe p hp).1) hT0 hft ee]; exact exactFns_sub _ hg, ee,
      Te, tys, tys', ts, u, ks, k, hT, rfl, rfl, hcmp⟩
  exact hEx hx _ _ hfa

/-- The values of the types of `foPosTyCheck` have encodings under `varOracle`, in environments of the
types of elements, and what relates to a value of such a type and is admitted is of the encoded type. -/
theorem foPos_enc (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {Te : Types} {tys tys' : List TypeBinding}
    (hTe : typesBelow C Te = true)
    (hT : TysAt (varOracle O C R0 Re Ls) C.names (sigOf C).quant (TeOf Te) (elemsAt C) tys tys')
    {F : List (Id × List Ty × Kind)} (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) {t : Ty} {k : Kind}
    (hc' : foPosTyCheck C F Te t k = true) (ht : erase t = t) :
    erase ((varOracle O C R0 Re Ls).resolve tys t) = (varOracle O C R0 Re Ls).resolve tys t ∧
      EncPos (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve tys t) k ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C)
        ((varOracle O C R0 Re Ls).resolve tys t) k := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  have hadm := fun {S ok K X D} => @admitsFwd_of O C R0 Re hO hTW hR hTWF hok hne _ hf _ _ _ hTe hT S ok K X D
  have hex := fun {ok X ts u ks k} => @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hT ok X ts u ks k
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc
  have hna := hna.imp id totalProg_sound
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  generalize varOracle O C R0 Re Ls = O1 at *
  have hpos := (posTyCheck_sound ownd _ (Nat.lt_succ_self _) hc').move (sigOf_extends hfa)
  exact posTy_enc hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hT elems
    (fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 hr) hpos
    (fun t k h => hk.plain Te tys tys' hT t k (h.mono id id fun hs => (hD _ _ _ hs).1))
    (fun _ _ _ _ h1 h2 h3 h4 => hex h1 h2 h3 h4)
    (fun _ _ _ _ hpt hg ee => hadm (fun s args k hs => (hD s args k hs).2.1 tys) hpt hg ee)
    (fun s args k hs => ⟨(hD s args k hs).2.1 tys, (hD s args k hs).2.2⟩) ht

/-- What the quantifiers that range over functions take of the coverage: their types hold functions as `FnsData`
says, with the sorts of `fnSortsOk`. -/
def fnsWayCheck (C : Coverage) (R0 Re : InputRead) : Bool :=
  C.sig.fns.isEmpty || fnsFoCheck C && fnSortsOk C R0 Re

/-- The functions that quantifiers range over correspond under `varOracle`. -/
theorem oneWay_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hok : C.Ok)
    (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfw : fnsWayCheck C R0 Re = true) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) :
    OneWay (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) := by
  by_cases hfns : C.sig.fns = []
  · exact fun _ _ _ _ _ ⟨_, h, _⟩ => by simp [hfns] at h
  simp only [fnsWayCheck, Bool.or_eq_true, List.isEmpty_iff, hfns, false_or, Bool.and_eq_true] at hfw
  obtain ⟨hak, hfs⟩ := hfw
  have ex := exactFns_of_fns hfns
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hs1 : SameRest O (varOracle O C R0 Re Ls) := encOracle_same hO
  have hrel : relAt O C R0 Re = relAt (varOracle O C R0 Re Ls) C R0 Re := elems_oracle hs1
  have hveq : veq O R0.program = veq (varOracle O C R0 Re Ls) R0.program := veq_oracle hs1
  obtain ⟨-, -, hfa, hTe, hki⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc
  obtain ⟨⟨-, hpk⟩, hna⟩ := hsc
  have ownd := own_of_check hbl hB hfx how
  refine C.oneWay hok (sigOf_extends hfa) (fun L k t t' hm p hp => elemsAt_lt (hTe L k t t' hm p hp))
    hB hFn (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1)
    (Inox.Rules.fRespects_noGraph_answered hO1 hR1 hT1) ?_ hk.keeps
    (fun Te tys tys' hT t k hft => hk.plain Te tys tys' hT t k (.base (by rw [ex]; exact hft) trivial))
    (elems_of_check hO1 hT1 hok h hi hc hbl hel) ownd (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk
    (fun _ _ _ _ hm => List.all_eq_true.1 hak _ hm) (hna.imp id totalProg_sound) (fun t k hm => ?_)
    (fun _ => ⟨tysAt_cover hO1 hT1 hok h hi hc, fun p hp => elemsAt_lt (cover_elems_lt h hc p hp)⟩)
    ((dataSortsCheck_sound hO1 (foFnTyCheck_sound ownd) hfs).move fun _ _ h => h.move (sigOf_extends hfa))
  · simp only [FnTyping.SameFns, InputRead.program, htot]
  · exact hEx (fun e => by have := hm.1; rw [← ex, e] at this; cases this) t k hm

/-- The values of the sorts `dataSorts` have encodings under `varOracle`. -/
theorem dataSorts_sound (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfw : fnsWayCheck C R0 Re = true) (hsc : varSigCheck C R0.program = true)
    (hvs : varSortsCheck C R0.program Re.program = true) {n : Nat} (hbl : belowCheck C = true)
    (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) :
    SortsPos (varOracle O C R0 Re Ls) C R0 Re (dataSorts C R0.program Re.program) := by
  have hsub : ∀ {e}, e ∈ dataSorts C R0.program Re.program → e ∈ C.fnSorts := keepAll_sub _
  simp only [varSortsCheck, Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true] at hvs
  rcases hvs with hvs | ⟨⟨hTe, hin⟩, href⟩
  · intro s args k hs
    have := hsub hs
    rw [hvs] at this; cases this
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hcov := tysAt_cover hO1 hT1 hok h hi hc (Q := (sigOf C).quant)
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  have hsc' := hsc
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc'
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc'
  have hna := hna.imp id totalProg_sound
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  have hadm := fun {S ok K X D} => @admitsFwd_of O C R0 Re hO hTW hR hTWF hok hne _ hf _ _ _ hTe hcov S ok K X D
  have hex := fun {ok X ts u ks k} => @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hcov ok X ts u ks k
  have hW := oneWay_of hO hTW hR hok h hi hc hU hne htot hfw hsc hbl how hel hf hEx hk
  generalize varOracle O C R0 Re Ls = O1 at *
  have sorts : DataSortsInv O1 R0.program Re.program (sigOf C) C.names _ _ _ := (sortInvCheck_sound hO1 (C := C) (refs := fnRefs C R0.program Re.program)
    (fun t k h => (posTyCheck_sound ownd _ (Nat.lt_succ_self _) h).move (sigOf_extends hfa))
    (F := dataSorts C R0.program Re.program) (keepAll_all _ _)).move
  obtain ⟨hpe, hsk⟩ := coverCheck_skips h
  intro s args k hd
  have r0 := Inox.Bridge.resolve_empty hO1
  exact ⟨hsub hd, (sorts s args k hd).2.1, dataSorts_pos hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
    (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hcov elems
    (fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 hr)
    (fun t k h ht => by
      have := hk.plain C.elems [] [] hcov t k (h.mono id id hsub) ht
      rwa [r0] at this)
    (fun ts u ks k h1 h2 h3 h4 => by have := hex h1 h2 h3 h4; rwa [r0] at this)
    (fun ts u ks k hpt hg ht => by
      have := hadm (fun s args k hs => (sorts s args k hs).2.1 []) hpt hg (by rw [r0]; exact ht)
      rwa [r0] at this) sorts
    (fun s args k hs tps _ => predsFwd_of_check hB hok hfa hFn hW hpe hsk hR1 hT1 href (tysAt_cover hO1 hT1 hok h hi hc))
    (fun s args k hs => invsFwd_of_check hB hok hfa hFn hW hpe hsk hR1 hT1 hin hcov (hsub hs)) hd⟩

/-- The values of the types `C.varFns` have encodings under `varOracle`. -/
theorem varsFwd_of (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hsc : varSigCheck C R0.program = true) {n : Nat}
    (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true) (hel : elemsCheck C R0 Re n = true)
    {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {F : List (Id × List Ty × Kind)}
    (hD : SortsPos (varOracle O C R0 Re Ls) C R0 Re F) (hfw : fnsWayCheck C R0 Re = true) (hvc : varFnsCheck C F = true) :
    VarsFwd (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
      (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) C.varFns := by
  have hO1 : (varOracle O C R0 Re Ls).Sound := encOracle_sound hO hTW hR hne
  have hT1 : (varOracle O C R0 Re Ls).Answered := encOracle_answered hO hTW hR hne
  have hR1 : (varOracle O C R0 Re Ls).Respects := encOracle_respects hO hTW hR hne
  have hfr := Inox.Rules.fRespects_noGraph_answered (P := R0.program) hO1 hR1 hT1
  intro Te k t t' hm hT vars v hv
  have hv1 := List.all_eq_true.1 hvc _ hm
  simp only [Bool.and_eq_true] at hv1
  obtain ⟨hTe, hrt⟩ := hv1
  have r0 := Inox.Bridge.resolve_empty hO1
  -- the types without refinements
  have pos : ∀ t k, foPosTyCheck C F Te t k = true → erase t = t →
      EncPos (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k ∧
      SameTy (varOracle O C R0 Re Ls) R0.program Re.program C.names (relAt (varOracle O C R0 Re Ls) C R0 Re)
        (fun _ => veq (varOracle O C R0 Re Ls) R0.program) (elemsAt C) (sigOf C) t k := fun t k h1 he => by
    have := (foPos_enc hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl how hel hf hEx hk hTe hT hD h1 he).2
    rwa [r0] at this
  have hadm := fun {S ok K X D} => @admitsFwd_of O C R0 Re hO hTW hR hTWF hok hne _ hf _ _ _ hTe hT S ok K X D
  have hex := fun {ok X ts u ks k} => @admitsExact_of O L C R0 Re hO hTW hR hok h hi hc hne _ hEx _ _ _ hTe hT ok X ts u ks k
  obtain ⟨-, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hF, hB, hfx⟩ := coverCheck_sigOf_fixed hO1 hT1 hok h hi hc
  have hFn := funs_sigOf hO1 hok hfa (sigOfCheck_plainFuns hc) (sigOfCheck_sound hc).2.1 hF hU
  have hSo : (sigOf C).Ok := sigOk_sound hok.1
  have hs : FnTyping.SameFns R0.program Re.program := by
    simp only [FnTyping.SameFns, InputRead.program, htot]
  have hsc' := hsc
  simp only [varSigCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsc'
  obtain ⟨⟨ht0, hpk⟩, hna⟩ := hsc'
  have hna := hna.imp id totalProg_sound
  have ownd := own_of_check hbl hB hfx how
  have elems := elems_of_check hO1 hT1 hok h hi hc hbl hel
  have hW := oneWay_of hO hTW hR hok h hi hc hU hne htot hfw hsc hbl how hel hf hEx hk
  have hall : exactFns C = [] → ∀ t v, (varOracle O C R0 Re Ls).admits Re.program t v = true := fun hx t v => by
    rw [varOracle_admits hx]; exact hTWF.admits t v
  generalize varOracle O C R0 Re Ls = O1 at *
  obtain ⟨hpe, hsk⟩ := coverCheck_skips h
  have hap := fun ks k f f' hr => apply_alike_base hB hSo hFn hR1 (ftOf_same hs) ht0 (ks := ks) (k := k)
    (f := f) (f' := f') hr
  -- the predicates, which may mention the variables in scope
  have hpred : ∀ Γ k x p p', termsCheck C Te ((x, k) :: Γ) p p' = true → ∀ vars vars' v v',
      VarsRel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) Γ
        vars vars' →
      Rel O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) k v v' →
      O1.holds R0.program (.Env [] (.Binding x v :: vars)) p = true →
        O1.holds Re.program (.Env [] (.Binding x v' :: vars')) p' = true := by
    intro Γ k x p p' hc vars vars' v v' ⟨V, hE, hL⟩ hv hp
    rw [← holds_envEV hT1 (envEV_cons hE x (Inox.Equivalent.eqv_refl v'))]
    refine termsCheck_fwd hB hok hfa hFn hW hpe hsk hR1 hT1 hc (env := .Env [] (.Binding x v :: vars))
      (env' := .Env [] (.Binding x v' :: V)) hT (fun y ky hy => ?_) hp
    simp only [List.lookup_cons] at hy
    by_cases e : y = x
    · subst e
      simp only [beq_self_eq_true, Option.some.injEq] at hy
      subst hy
      exact ⟨v, v', by simp [env_vars, lookup_var], by simp [env_vars, lookup_var], hv⟩
    · have e' : (y == x) = false := by simpa using e
      simp only [e'] at hy
      obtain ⟨a, a', h3, h4, h5⟩ := hL y ky hy
      exact ⟨a, a', by simpa [env_vars, lookup_var, e] using h3, by simpa [env_vars, lookup_var, e] using h4, h5⟩
  -- the functions of types whose results have refinements
  have hfnE : ∀ ts ts' u ks k, fnEncCheck C F Te ts ts' u ks k = true →
      FnEnc O1 R0.program Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C)
        (sigOf C) ts ts' u ks k := by
    intro ts ts' u ks k hf
    simp only [fnEncCheck, Bool.and_eq_true, List.any_eq_true] at hf
    obtain ⟨⟨⟨⟨⟨⟨g, gk⟩, hg, hg1, hg2⟩, h1⟩, h3⟩, h4⟩, h5⟩ := hf
    cases tyEq_eq hg1
    cases kindEq_eq hg2
    have hets := erase_all_erase_all ts
    have ha0 := fnTyCheck_sound ownd _ (Nat.lt_succ_self _) h1
    have hut : erase (.TupleType (erase_all ts)) = .TupleType (erase_all ts) := by simp only [erase, hets]
    have ee : erase (.FunctionType ts u) = .FunctionType (erase_all ts) (erase u) := by simp only [erase]
    have hal := posTy_base (X := fun t k => (atTy (elemTy C.elems) Te t, k) ∈ exactFns C) (G := fun t k => (atTy (elemTy C.elems) Te t, k) ∈ C.fnKinds)
      (D := fun s args k => (s, args, k) ∈ F) hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hna
      (coverCheck_fo_sigOf h).1 (coverCheck_fo_sigOf h).2 hpk hFn.2.2.2 hs hT elems hap
      (fun t k h he => by
        have := hk.plain Te [] [] hT t k (h.mono id id fun hs => (hD _ _ _ hs).1) he
        rwa [r0] at this) (fun ts u ks k h1 h2 h3 h4 => by have := hex h1 h2 h3 h4; rwa [r0] at this)
      (ha0.move (sigOf_extends hfa)) hut h3
    have ad := hadm (fun s args k hs => (hD s args k hs).2.1 [])
      (PosTy.fn hg ha0 h3 (posTyCheck_sound ownd _ (Nat.lt_succ_self _) h4)) hg (by
        rw [r0]; simp only [erase, hets, erase_erase])
    rw [r0] at ad
    have had : ∀ vars f f', O1.has_type R0.program (.Env [] vars) f (.FunctionType ts u) = true →
        RelE O1 Re.program C.names (relAt O1 C R0 Re) (fun _ => veq O1 R0.program) (elemsAt C) (sigOf C) (.fn ks k)
          f f' →
        admissible O1 Re.program (O1.lambdas Re.program) (encTy C.names (erase (.FunctionType ts u))) f' = true →
          admitted O1 Re.program (encTy C.names (erase (.FunctionType ts u))) f' = true := by
      intro vars f f' hf1 hr hc
      have ha1 := FnTyping.typed_admitted hO1 hT1 hf1
      rw [env_types, r0, admitted_erase (u := erase (.FunctionType ts u)) (erase_erase _).symm] at ha1
      rw [ee] at hc ha1 ⊢
      refine ad.adm f f' ha1 (fun has => ?_) hr hc
      -- where bodies may assume propositions, the parameters have no refinements
      have hts : erase_all ts = ts := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h5
        rcases h5 with h5 | h5
        · exact tysEq_eq h5.1
        · exact absurd ((show C.sig.asms = true from has).symm.trans h5.1) (by simp)
      have := typed_erase_result hO1 hT1 hts hf1
      rw [hts]
      rwa [has_type_vars hO1 hT1 (by simp only [erase, hts, erase_erase]) _ vars []] at this
    obtain ⟨p1, p2⟩ := pos _ _ h4 (erase_erase u)
    have hal1 := fun vars vars' => hal.1 vars vars'
    simp only [encTy] at hal1
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h5
    rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have hts := tysEq_eq h5
      cases tysEq_eq h6
      refine ⟨hal.1, hal.2, p1, p2,
        had, fun f hf => ?_, by rw [erase_all_enc], fun vars vs' => ?_, fun vars vars' vs' hv => ?_,
        hna.imp id fun h => ⟨h, hts⟩⟩
      · rw [ee] at hf ⊢
        exact ad.fwd f hf
      · have w := (hal1 vars vars).wf (.TupleV vs')
        rw [hts] at w
        exact hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) w
      · obtain ⟨v, hv, hr⟩ := (hal1 vars vars').back _ ((tupleV_iff hO1 hT1).2 (by rw [hts]; exact hv))
        obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr.1.choose_spec.1 rfl
        exact ⟨vs, (tupleV_iff hO1 hT1).1 (hts ▸ hv), hr⟩
    · have hra := (refArgCheck_sound _ (Nat.lt_succ_self _) h6).move (sigOf_extends hfa)
      obtain ⟨a1, -, a3⟩ := refArg_alike hB hSo (Coverage.funs_parts hok hF).2.2 hT1 hT hra
      have her := hra.erased
      simp only [erase, encTy, Ty.TupleType.injEq] at her a3
      refine ⟨hal.1, hal.2, p1, p2,
        had, fun f hf => ?_, her, fun vars vs' => ?_, fun vars vars' vs' hv => ?_,
        .inl (show C.sig.asms = false by simpa using h5)⟩
      · rw [ee] at hf ⊢
        exact ad.fwd f hf
      · exact hT1.wfc_asked (fun qa => by simp only [Oracle.rhsWith]) (hT1.wfc (a1.wfP vars (.TupleV vs')))
      · have hv := (tupleV_iff hO1 hT1).2 hv
        obtain ⟨v, hv1, hr⟩ := a1.back vars vars' _ hv
        obtain ⟨vs, _, rfl, e⟩ := rel_tuple_inv hr rfl
        obtain ⟨_, -, hr'⟩ := (hal1 vars vars').back _ (a3 vars' _ hv)
        exact ⟨vs, (tupleV_iff hO1 hT1).1 hv1, hr.toE, hr'.2⟩
  have enc := refTy_enc hB hR1 hk.keeps hSo hFn ht0 (ftOf_same hs) hs hap
    (fun t k ht => ⟨ht.1, (pos t k ht.2 ht.1).1⟩) hpred hfnE
    (fun ps ps' u ks k hp => by
      simp only [piEncCheck, Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨⟨⟨⟨h1, hx⟩, h2⟩, h3⟩, h4⟩ := hp
      refine piEnc_of_fnEnc hO1 hT1 (hfnE _ _ _ _ _ h1) (fun f f' hr hc => ?_) (tysEq_eq h2) (tysEq_eq h3) h4
      obtain ⟨ps, b, e, rfl⟩ := relE_closure hO1 hr
      unfold admitted
      simp only [hc, Bool.true_and, Bool.or_eq_true]
      exact .inr (hall (by simpa using hx) _ _))
    (refTyCheck_sound _ (Nat.lt_succ_self _) hrt)
  obtain ⟨w, v', q, hr, ht⟩ := enc.fwd vars v hv
  exact ⟨w, v', q, .inr hfr, hr, fun vars' => ht vars' (varsRel_nil _ _)⟩

/-- A solution of the input gives one of the encoded input under `varOracle`, where the checks hold. -/
theorem solution_vars (hO : O.Sound) (hTW : O.Answered) (hR : O.Respects) (hTWF : O.TypingWF Re.program)
    (hok : C.Ok) (h : coverCheck L C R0 Re = true)
    (hi : Interprets Re.interps (mergeInterps C.plain.sig Re)) (hc : sigOfCheck C = true)
    (hU : UnintsAt C R0.program Re.program (elemsAt C)) (hne : R0.program ≠ Re.program)
    (htot : R0.total = Re.total) (hfw : fnsWayCheck C R0 Re = true) (hsc : varSigCheck C R0.program = true)
    (hvc : varFnsCheck C (dataSorts C R0.program Re.program) = true)
    (hvs : varSortsCheck C R0.program Re.program = true)
    {n : Nat} (hbl : belowCheck C = true) (how : ownCheck C R0 Re n = true)
    (hel : elemsCheck C R0 Re n = true) {Ls : List LambdaEntry} (hf : FnsForward O C R0 Re Ls) (hEx : ExactAdmits O C R0 Re Ls) {plain : Ty → Prop}
    (hk : VarKeeps (varOracle O C R0 Re Ls) C R0 Re plain) {vs : List Value} (hs : Solves O R0 vs) :
    ∃ vs', InputSolution (varOracle O C R0 Re Ls) Re vs' :=
  solution_at (encOracle_sound hO hTW hR hne) (encOracle_answered hO hTW hR hne) hok h hi hc hU
    (oneWay_of hO hTW hR hok h hi hc hU hne htot hfw hsc hbl how hel hf hEx hk)
    (varsFwd_of hO hTW hR hTWF hok h hi hc hU hne htot hsc hbl how hel hf hEx hk
      (dataSorts_sound hO hTW hR hTWF hok h hi hc hU hne htot hfw hsc hvs hbl how hel hf hEx hk) hfw hvc)
    (hs.sameAt (encOracle_sameAt hO hTW hR hne))

end

end Inox.BagInput
