/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.LinkAccepts
public import Inox.Joined.LinkTyped
import all Inox.Semantics

@[expose] public section

/-!
# The chosen link names what lowered expressions use across all types

Part 5 of [What a certificate passes](../../../doc/accepted-checks.md) checks the link (`linkCheck`,
`typedCheck`, `fnTCheck`, `perLinkOk`). `Inox.Joined.LinkAccepts` proves `ctxAt_plainVars` only for
variables of `plainVarTy`, `funAt_plainFn` only for functions without type parameters,
`ctorAt_oneInst` only for single-instance constructors, and `Link.choose_of_first` only for the
first arm of `Link.choose`.

This module generalizes those obligations across **all types** (`Link.sig`, `Link.ctx`,
`Link.choose`, `Link.chooseAs`):

- **Link selection**: `link_choose_links`, `link_choose_of_bare`, `link_choose_of_rich`,
  `link_choose_of_looseLets`, `linkCheck_of_base`, `linkCheck_of_withRefs`, and `linkCheckAt_of_on`.
- **`tenv` & `kindAt` across all types**: `instTy_absTys`, `kindAt_link_eq` (the signature of any
  link has `(L.sig R).kindAt T = kindOfTy (L.sig R) T` unconditionally for every type `T`),
  plus exact `kindAt` lemmas for refinements, type-parameter wrappers, ADTs, tuples, dependent
  tuples (`SigmaType`), sets, maps, function types (`FunctionType`), and dependent function types
  (`PiType`).
- **Kind-table completeness (`kA`, `ekOf`, `tabK`, `smKind`, `compKind`)**: mutual inductions
  showing every kind computed by `Link` matches `LSig.kindAt` across all types.
- **All-types `CtxAt`**: `LinkVarOk` and `ctxAt_linkVars`, strictly generalizing
  `ctxAt_plainVars` to plain scalars, refined ADTs, wrapped type parameters, ADTs (`dataKind` and
  `fnSort`), tuples, collections/rich ADTs (`smKind`), `Link.fk` types, and function-value codes
  (`ψ` / `cg`).
- **Complete `LSig` naming**: calls (generic, plain, refined-invariant, `rfuns`, applications,
  monomorphic/polymorphic uninterpreted calls, generic functions, floating-point), typings and
  lemmas (`lemmas`, `typs`, `holdsP`), lambdas (`lm`, `lc`, `lf`, `lamArgs`, `lamDefs`, `lamRens`,
  `lamKind`), ADTs/constructors/fields/wrappers/invariants/quotients, and sets/maps (`constOf`,
  `mergeOf`, `eqSorts`, `clSorts`, `injSorts`).
- **Lowering & `qArms` corollaries**: `lower_accepts_link`, `lower_accepts_prop_link`,
  `lowerC_accepts_link`, and `qArms_of_typed_link` over all types (`L.linkVars R`).
-/

namespace Inox.Rules.Coverage

open Inox.Semantics Inox.Bridge Inox.Joined Inox.Lowered

/-! ## Link selection across all arms of `Link.choose` -/

/-- `Link.choose` selects a link satisfying `linkCheck` whenever its initial `chooseAs … false`
arm does. -/
theorem link_choose_of_initial [ByResults] {certificate : Logos.Sexp} {checked : Checked}
    {R : InputRead} {r : TermSteps} {own : List (Id × Id)}
    (h : linkCheck R r (Link.chooseAs certificate checked R r false own) = true) :
    linkCheck R r (Link.choose certificate checked R r own) = true := by
  rw [Link.choose_of_first h]
  exact h

/-- `Link.choose` selects a link satisfying `linkCheck` whenever any arm it tries does:
the default link, the `bare := true` link, the `rich := true` link (when `hasRich R`), or the
`looseLets := true` link (when `R.total = false`). -/
theorem link_choose_links [ByResults] {certificate : Logos.Sexp} {checked : Checked}
    {R : InputRead} {r : TermSteps} {own : List (Id × Id)}
    (h :
      let L0 := Link.chooseAs certificate checked R r false own
      let L1 :=
        if L0.θs.isEmpty then L0 else
        let is := (Link.found R r).finsts
        if L0.θs.all (fun (f, _) => is.any fun (f', θ, _) => f' == f && !θ.isEmpty) || linkCheck R r L0
        then L0 else
        let B := Link.chooseAs certificate checked R r false own (bare := true)
        if linkCheck R r B then B else L0
      linkCheck R r L0 = true ∨
      linkCheck R r (Link.chooseAs certificate checked R r false own (bare := true)) = true ∨
      (hasRich R = true ∧
        linkCheck R r (Link.chooseAs certificate checked R r true own) = true) ∨
      (R.total = false ∧ linkCheck R r { L1 with looseLets := true } = true)) :
    linkCheck R r (Link.choose certificate checked R r own) = true := by
  unfold Link.choose
  dsimp only
  rcases h with h0 | hB | ⟨hr, hR⟩ | ⟨ht, hLs⟩
  · by_cases hE : (Link.chooseAs certificate checked R r false own).θs.isEmpty = true <;>
      simp [hE, h0]
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

/-- `linkCheck` holds when the link has no quotients, satisfies `giOk`, and passes `lemsCheck` and
`linkCheckAt` without `ur`. -/
theorem linkCheck_of_base [ByResults] {R : InputRead} {r : TermSteps} {L : Link}
    (hq : L.quots = none) (hg : giOk R r L = true)
    (hl : lemsCheck R r { L with ur := [] } = true)
    (hc : linkCheckAt R r { L with ur := [] } = true) :
    linkCheck R r L = true := by
  simp [linkCheck, hq, hg, hl, hc]

/-- `linkCheck` holds when the link has no quotients, satisfies `giOk`, has non-empty `refsOf`,
and passes `lemsCheck` and `linkCheckAt` with `Link.withRefs`. -/
theorem linkCheck_of_withRefs [ByResults] {R : InputRead} {r : TermSteps} {L : Link}
    (hq : L.quots = none) (hg : giOk R r L = true)
    (hrefs : (L.refsOf R).isEmpty = false)
    (hl : lemsCheck R r (L.withRefs R r) = true)
    (hc : linkCheckAt R r (L.withRefs R r) = true) :
    linkCheck R r L = true := by
  simp [linkCheck, hq, hg, hrefs, hl, hc]

/-- `Link.chooseAs` returns a link satisfying `linkCheck` whenever its `withTypFnsK` refinement
does, or when it keeps a link already satisfying `linkCheck`. -/
theorem chooseAs_of_last [ByResults] {certificate : Logos.Sexp} {checked : Checked}
    {R : InputRead} {r : TermSteps} {rich bare : Bool} {own : List (Id × Id)}
    (h :
      let L := (((((((Link.chooseWith certificate checked R r true rich own bare).untwin R r).withQuantTys R r).withPathTys
        checked R r).withAlphaTys R).withDeepTys R r).withQuantGuards R r).withTruths R r
      let U := L.withUnintTys R
      let L := if (U.tys.zip L.tys).any (fun (t, t') => !tyEq 100 t.2.2 t'.2.2) && linkCheck R r U then U else L
      let F := (L.withFieldApps R).withResultApps R
      let C := L.withResultCodes R
      let X := if (F.ψ.length != L.ψ.length || F.ψr.length != L.ψr.length) && linkCheck R r F then F else
        if C.ψr.length != L.ψr.length && !linkCheck R r L && linkCheck R r C then C else
        if L.lf.any (fun p => "lamB$".isPrefixOf p.1) && !linkCheck R r L then
          (((((((Link.chooseWith certificate checked R r false rich own bare).untwin R r).withQuantTys R r).withPathTys
            checked R r).withAlphaTys R).withDeepTys R r).withQuantGuards R r).withTruths R r
        else L
      let W := X.withLemmas R r
      let W := if !W.lem.isEmpty && linkCheck R r W then W else X
      let T := W.withTruthPreds R r
      let T := if !T.tp.isEmpty && linkCheck R r T then T else W
      linkCheck R r T = true) :
    linkCheck R r (Link.chooseAs certificate checked R r rich own bare) = true := by
  unfold Link.chooseAs
  dsimp only
  split
  · next hk => exact (Bool.and_eq_true_iff.mp hk).2
  · exact h

/-! ## `absTys` is the identity on types, so `(L.sig R).kindAt = kindOfTy (L.sig R)` -/

theorem lookup_absTys (as : List Id) (a : Id) :
    (absTys as).lookup a = if a ∈ as then some (.TypeParameter a) else none := by
  induction as with
  | nil => simp [absTys]
  | cons b bs ih =>
    simp only [absTys, List.map_cons, List.lookup_cons, List.mem_cons]
    by_cases h : a = b
    · subst h; simp
    · simp [h, ih]

mutual
/-- Instantiating a type under `absTys` leaves it unchanged. -/
theorem instTy_absTys (as : List Id) : ∀ T : Ty, instTy (absTys as) T = T
  | .TypeParameter a => by
    simp only [instTy, lookup_absTys]
    split <;> rfl
  | .TupleType ts => by simp only [instTy, instTys_absTys as ts]
  | .SetType u => by simp only [instTy, instTy_absTys as u]
  | .BagType u => by simp only [instTy, instTy_absTys as u]
  | .MapType u w => by simp only [instTy, instTy_absTys as u, instTy_absTys as w]
  | .FunctionType ts u => by simp only [instTy, instTys_absTys as ts, instTy_absTys as u]
  | .ADTType c ts => by simp only [instTy, instTys_absTys as ts]
  | .RefinementType x u p => by simp only [instTy, instTy_absTys as u]
  | .PiType ps u => by simp only [instTy, instPs_absTys as ps, instTy_absTys as u]
  | .SigmaType ps u => by simp only [instTy, instPs_absTys as ps, instTy_absTys as u]
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .UnitType
  | .RoundingModeType | .BVType _ _ | .FPType _ _ | .PropType => rfl
/-- `instTy_absTys` on lists of types. -/
theorem instTys_absTys (as : List Id) : ∀ ts : List Ty, instTys (absTys as) ts = ts
  | [] => rfl
  | t :: ts => by simp only [instTys, instTy_absTys as t, instTys_absTys as ts]
/-- `instTy_absTys` on parameter lists. -/
theorem instPs_absTys (as : List Id) : ∀ ps : List Param, instPs (absTys as) ps = ps
  | [] => rfl
  | .Param x t :: ps => by simp only [instPs, instTy_absTys as t, instPs_absTys as ps]
end

mutual
/-- `tyAt` under `absTys` leaves every type unchanged. -/
theorem tyAt_absTys (as : List Id) : ∀ T : Ty, tyAt (absTys as) T = T
  | .TypeParameter a => by
    simp only [tyAt, lookup_absTys]
    split <;> rfl
  | .TupleType ts => by simp only [tyAt, tysAt_absTys as ts]
  | .SetType u => by simp only [tyAt, tyAt_absTys as u]
  | .BagType u => by simp only [tyAt, tyAt_absTys as u]
  | .MapType u w => by simp only [tyAt, tyAt_absTys as u, tyAt_absTys as w]
  | .FunctionType ts u => by simp only [tyAt, tysAt_absTys as ts, tyAt_absTys as u]
  | .ADTType s ts => by simp only [tyAt, tysAt_absTys as ts]
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .UnitType
  | .RoundingModeType | .BVType _ _ | .FPType _ _ | .RefinementType _ _ _
  | .PiType _ _ | .SigmaType _ _ | .PropType => rfl
/-- `tyAt_absTys` on lists of types. -/
theorem tysAt_absTys (as : List Id) : ∀ ts : List Ty, tysAt (absTys as) ts = ts
  | [] => rfl
  | t :: ts => by simp only [tysAt, tyAt_absTys as t, tysAt_absTys as ts]
end

theorem map_tyAt_absTys (as : List Id) (ts : List Ty) :
    ts.map (tyAt (absTys as)) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [tyAt_absTys, ih]

/-- For every link `L`, input `R`, and type `T`, `(L.sig R).kindAt T = kindOfTy (L.sig R) T`. -/
theorem kindAt_link_eq (L : Link) (R : InputRead) (T : Ty) :
    (L.sig R).kindAt T = kindOfTy (L.sig R) T := by
  simp only [LSig.kindAt, Link.sig, instTy_absTys]

/-- The stored type of `A` in `L.sig R` is `closedErase A`. -/
theorem storedTy_link_eq (L : Link) (R : InputRead) (A : Ty) :
    (L.sig R).storedTy A = closedErase A := by
  rw [storedTy_eq]
  simp only [Link.sig, instTy_absTys]

/-! ## `kindAt` across all type constructors -/

theorem kindAt_ref_link (L : Link) (R : InputRead) (x : Id) (T : Ty) (p : Expr) :
    (L.sig R).kindAt (.RefinementType x T p) = (L.sig R).kindAt T := by
  simp only [kindAt_link_eq, kindOfTy]

theorem kindAt_baseTy_link (L : Link) (R : InputRead) : ∀ T : Ty,
    (L.sig R).kindAt (baseTy T) = (L.sig R).kindAt T
  | .RefinementType _ T _ => by
    simp only [baseTy, kindAt_baseTy_link L R T, kindAt_ref_link]
  | T => by cases T <;> rfl

theorem kindAt_wrap_link (L : Link) (R : InputRead) {a c s : Id}
    (hτ : L.τ.lookup a = some c) (hτs : L.τs.lookup a = some s) :
    (L.sig R).kindAt (.TypeParameter a) = some (.wrap (a, c)) := by
  simp [kindAt_link_eq, kindOfTy, Link.sig, hτ, hτs]

theorem kindAt_adt_exact (L : Link) (R : InputRead) (s : Id) (tps : List Ty) :
    (L.sig R).kindAt (.ADTType s tps) = some (.data (L.nm s (erase_all tps))) := by
  simp [kindAt_link_eq, kindOfTy, Link.sig]

theorem kindAt_fn_link (L : Link) (R : InputRead) {As : List Ty} {B : Ty} {g : Id}
    (h : fnTyGraph (L.cg R) (erase (.FunctionType As B)) = some g) :
    (L.sig R).kindAt (.FunctionType As B) = some (.code g) := by
  simp [kindAt_link_eq, kindOfTy, Link.sig, h]

theorem kindAt_pi_link (L : Link) (R : InputRead) {ps : List Param} {B : Ty} {g : Id}
    (h : fnTyGraph (L.cg R) (erase (.PiType ps B)) = some g) :
    (L.sig R).kindAt (.PiType ps B) = some (.code g) := by
  simp [kindAt_link_eq, kindOfTy, Link.sig, h]

theorem kindAt_set_link (L : Link) (R : InputRead) {A : Ty} {k : LK}
    (h : (L.sig R).kindAt A = some k) :
    (L.sig R).kindAt (.SetType A) = some (.mset (closedErase A) k) := by
  rw [kindAt_set h, storedTy_link_eq]

theorem kindAt_map_link (L : Link) (R : InputRead) {A B : Ty} {k w : LK}
    (hA : (L.sig R).kindAt A = some k) (hB : (L.sig R).kindAt B = some w) :
    (L.sig R).kindAt (.MapType A B) = some (.mmap (closedErase A) (closedErase B) k w) := by
  rw [kindAt_map hA hB, storedTy_link_eq, storedTy_link_eq]

theorem kindAt_tuple_link (L : Link) (R : InputRead) {Ts : List Ty} {ks : List LK}
    (h : kindsOfTys (L.sig R) Ts = some ks) :
    (L.sig R).kindAt (.TupleType Ts) = some (.tuple ks) := by
  simp [kindAt_link_eq, kindOfTy, h]

theorem kindAt_sigma_link (L : Link) (R : InputRead) {ps : List Param} {U : Ty}
    {ks : List LK} {k : LK}
    (hU : (L.sig R).kindAt U = some k) (hps : kindsOfPs (L.sig R) ps = some ks) :
    (L.sig R).kindAt (.SigmaType ps U) = some (.tuple (ks ++ [k])) := by
  rw [kindAt_link_eq] at hU ⊢
  simp [kindOfTy, hU, hps]

theorem kindsOfPs_append_singleton (S : LSig) {ps : List Param} {U : Ty}
    {ks : List LK} {k : LK} (hU : kindOfTy S U = some k) :
    kindsOfTys S (param_types ps ++ [U]) = some (ks ++ [k]) ↔ kindsOfPs S ps = some ks := by
  induction ps generalizing ks with
  | nil =>
    simp only [param_types, List.nil_append, kindsOfTys, kindsOfPs, hU, Option.bind_some,
      Option.map_some, Option.some.injEq]
    constructor
    · intro h; cases ks with
      | nil => rfl
      | cons a as => simp at h
    · rintro rfl; rfl
  | cons p ps ih =>
    cases p with
    | Param x T =>
      simp only [param_types, List.cons_append, kindsOfTys, kindsOfPs]
      cases hT : kindOfTy S T with
      | none => simp
      | some kt =>
        simp only [Option.bind_some, Option.map_eq_some_iff]
        constructor
        · rintro ⟨ks', hks', heq⟩
          cases ks with
          | nil => simp at heq
          | cons k0 ks0 =>
            simp only [List.cons_append, List.cons.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact ⟨ks0, (ih.mp hks'), rfl⟩
        · rintro ⟨ks', hks', rfl⟩
          exact ⟨ks' ++ [k], ih.mpr hks', by simp⟩

/-- `kindAt` of a dependent tuple agrees with that of its flat tuple representation. -/
theorem kindAt_sigma_eq_tuple (L : Link) (R : InputRead) (ps : List Param) (U : Ty) :
    (L.sig R).kindAt (.SigmaType ps U) =
      (L.sig R).kindAt (.TupleType (param_types ps ++ [U])) := by
  simp only [kindAt_link_eq, kindOfTy]
  have aux : ∀ ps : List Param,
      (kindOfTy (L.sig R) U).bind (fun k => (kindsOfPs (L.sig R) ps).map fun ks => ks ++ [k]) =
        kindsOfTys (L.sig R) (param_types ps ++ [U]) := by
    intro ps
    induction ps with
    | nil =>
      simp only [param_types, List.nil_append, kindsOfPs, kindsOfTys]
      cases kindOfTy (L.sig R) U <;> simp
    | cons p ps ih =>
      cases p with
      | Param x T =>
        simp only [param_types, List.cons_append, kindsOfPs, kindsOfTys]
        cases hT : kindOfTy (L.sig R) T with
        | none =>
          cases kindOfTy (L.sig R) U <;> simp
        | some kt =>
          rw [← ih]
          cases kindOfTy (L.sig R) U with
          | none => simp
          | some k =>
            cases kindsOfPs (L.sig R) ps <;> simp
  have := aux ps
  cases hU : kindOfTy (L.sig R) U with
  | none =>
    simp only [hU, Option.none_bind] at this ⊢
    rw [← this]; rfl
  | some k =>
    simp only [hU, Option.some_bind] at this ⊢
    rw [← this]
    cases kindsOfPs (L.sig R) ps <;> simp

/-! ## Completeness of `Link`'s kind helpers (`kA`, `ekOf`, `tabK`, `smKind`, `compKind`) -/

private theorem fnTyGraph_cgFn_eq {L : Link} {R : InputRead} {T : Ty} {g : Id}
    (h : L.cgFn R T = some g) : fnTyGraph (L.cg R) T = some g := by
  unfold Link.cgFn at h
  exact (Option.filter_eq_some_iff.mp h).1

/-- Mutual soundness/agreement of `kA` with `(L.sig R).kindAt` across all types.
The side conditions are precisely that every wrapper in `L.τ` also has a sort in `L.τs`, and that
every collection element/key/value type is closed so `closedErase` equals `some (erase _)`. -/
mutual
def KaCompat (L : Link) (R : InputRead) : Ty → Prop
  | .TypeParameter a => ∀ c, L.τ.lookup a = some c → (L.τs.lookup a).isSome = true
  | .ADTType _ _ => True
  | .RefinementType _ T _ => KaCompat L R T
  | .TupleType Ts => KaCompatL L R Ts
  | .SetType A => closedTy A = true ∧ KaCompat L R A
  | .MapType A B => closedTy A = true ∧ closedTy B = true ∧ KaCompat L R A ∧ KaCompat L R B
  | .SigmaType ps U => KaCompatP L R ps ∧ KaCompat L R U
  | _ => True
def KaCompatL (L : Link) (R : InputRead) : List Ty → Prop
  | [] => True
  | T :: Ts => KaCompat L R T ∧ KaCompatL L R Ts
def KaCompatP (L : Link) (R : InputRead) : List Param → Prop
  | [] => True
  | .Param _ T :: ps => KaCompat L R T ∧ KaCompatP L R ps
end

mutual
/-- For any type `T` satisfying `KaCompat L R T`, if `kA` computes a kind `k` (using `Link.nmE`
and `Link.cgFn R`), then `(L.sig R).kindAt T = some k`. Covers all types: scalars, bit-vectors,
floats, rounding modes, type-parameter wrappers, ADTs, refinements, tuples, sets, maps, function
values (`FunctionType`, `PiType`), and dependent tuples (`SigmaType`). -/
theorem kA_kindAt_all {L : Link} {R : InputRead} {dom : Id → List Ty → Bool} :
    ∀ {T : Ty} {k : LK}, KaCompat L R T →
      kA L.τ dom L.nmE (L.cgFn R) T = some k → (L.sig R).kindAt T = some k
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .RealType, _, _, h
  | .StringType, _, _, h | .CharType, _, _, h | .UnitType, _, _, h
  | .RoundingModeType, _, _, h => by
    simp only [kA, Option.some.injEq] at h; subst h; simp [kindAt_link_eq, kindOfTy]
  | .BVType s w, _, _, h => by
    simp only [kA] at h; split at h
    · cases h; simp [kindAt_link_eq, kindOfTy]
    · cases h
  | .FPType e s, _, _, h => by
    simp only [kA] at h; split at h
    · cases h; simp [kindAt_link_eq, kindOfTy]
    · cases h
  | .TypeParameter a, _, hc, h => by
    simp only [kA, Option.map_eq_some_iff] at h
    obtain ⟨c, hτ, rfl⟩ := h
    obtain ⟨s, hτs⟩ := Option.isSome_iff_exists.mp (hc c hτ)
    exact kindAt_wrap_link L R hτ hτs
  | .ADTType s tps, _, _, h => by
    simp only [kA] at h; split at h
    · cases h; simpa [Link.nmE] using kindAt_adt_exact L R s tps
    · cases h
  | .RefinementType _ T _, _, hc, h => by
    rw [kindAt_ref_link]; exact kA_kindAt_all hc h
  | .TupleType Ts, _, hc, h => by
    simp only [kA, Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, rfl⟩ := h
    exact kindAt_tuple_link L R (kAs_kindsOfTys_all hc hks)
  | .SetType A, _, hc, h => by
    simp only [kA, Option.map_eq_some_iff] at h
    obtain ⟨kA', hkA, rfl⟩ := h
    rw [kindAt_set_link L R (kA_kindAt_all hc.2 hkA)]
    simp [closedErase, hc.1]
  | .MapType A B, _, hc, h => by
    simp only [kA] at h
    cases hkA : kA L.τ dom L.nmE (L.cgFn R) A with
    | none => simp [hkA] at h
    | some kA' =>
      cases hkB : kA L.τ dom L.nmE (L.cgFn R) B with
      | none => simp [hkA, hkB] at h
      | some kB' =>
        simp only [hkA, hkB, Option.some.injEq] at h; subst h
        rw [kindAt_map_link L R (kA_kindAt_all hc.2.2.1 hkA) (kA_kindAt_all hc.2.2.2 hkB)]
        simp [closedErase, hc.1, hc.2.1]
  | .FunctionType As B, _, _, h => by
    simp only [kA, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    exact kindAt_fn_link L R (fnTyGraph_cgFn_eq hg)
  | .PiType ps B, _, _, h => by
    simp only [kA, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    exact kindAt_pi_link L R (fnTyGraph_cgFn_eq hg)
  | .SigmaType ps U, _, hc, h => by
    simp only [kA, Option.map_eq_some_iff] at h
    obtain ⟨allKs, hps, rfl⟩ := h
    cases hU : kA L.τ dom L.nmE (L.cgFn R) U with
    | none =>
      simp only [hU] at hps
      have : ∀ ps : List Param, kPs L.τ dom L.nmE (L.cgFn R) ps none = none := fun ps => by
        induction ps with
        | nil => rfl
        | cons p ps ih => cases p; simp [kPs, ih]
      simp [this] at hps
    | some kU =>
      simp only [hU] at hps
      obtain ⟨ks, hks, rfl⟩ := kPs_kindsOfPs_all hc.1 hps
      exact kindAt_sigma_link L R (kA_kindAt_all hc.2 hU) hks
  | .PropType, _, _, h | .BagType _, _, _, h => by simp [kA] at h

/-- `kAs` matches `kindsOfTys (L.sig R)` across lists of types. -/
theorem kAs_kindsOfTys_all {L : Link} {R : InputRead} {dom : Id → List Ty → Bool} :
    ∀ {Ts : List Ty} {ks : List LK}, KaCompatL L R Ts →
      kAs L.τ dom L.nmE (L.cgFn R) Ts = some ks → kindsOfTys (L.sig R) Ts = some ks
  | [], ks, _, h => by simp only [kAs, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, ks, hc, h => by
    simp only [kAs] at h
    cases hk : kA L.τ dom L.nmE (L.cgFn R) T with
    | none => simp [hk] at h
    | some k0 =>
      cases hks : kAs L.τ dom L.nmE (L.cgFn R) Ts with
      | none => simp [hk, hks] at h
      | some ks0 =>
        simp only [hk, hks, Option.some.injEq] at h; subst h
        have h1 : kindOfTy (L.sig R) T = some k0 := by
          rw [← kindAt_link_eq]; exact kA_kindAt_all hc.1 hk
        have h2 := kAs_kindsOfTys_all hc.2 hks
        simp [kindsOfTys, h1, h2]

/-- `kPs` matches `kindsOfPs (L.sig R)` across parameter lists. -/
theorem kPs_kindsOfPs_all {L : Link} {R : InputRead} {dom : Id → List Ty → Bool} :
    ∀ {ps : List Param} {tail allKs : List LK}, KaCompatP L R ps →
      kPs L.τ dom L.nmE (L.cgFn R) ps (some tail) = some allKs →
      ∃ ks, kindsOfPs (L.sig R) ps = some ks ∧ allKs = ks ++ tail
  | [], tail, allKs, _, h => by
    simp only [kPs, Option.some.injEq] at h; exact ⟨[], rfl, h.symm⟩
  | .Param _ T :: ps, tail, allKs, hc, h => by
    simp only [kPs] at h
    cases hk : kA L.τ dom L.nmE (L.cgFn R) T with
    | none => simp [hk] at h
    | some k0 =>
      cases hks : kPs L.τ dom L.nmE (L.cgFn R) ps (some tail) with
      | none => simp [hk, hks] at h
      | some rest =>
        simp only [hk, hks, Option.some.injEq] at h; subst h
        have h1 : kindOfTy (L.sig R) T = some k0 := by
          rw [← kindAt_link_eq]; exact kA_kindAt_all hc.1 hk
        obtain ⟨ks, hks', rfl⟩ := kPs_kindsOfPs_all hc.2 hks
        exact ⟨k0 :: ks, by simp [kindsOfPs, h1, hks'], rfl⟩
end

/-- `KaCompat` for types handled by `ekOf` / `smKind` (which contain no function values). -/
mutual
def EkCompat (L : Link) (R : InputRead) : Ty → Prop
  | .TypeParameter a => ∀ c, L.τ.lookup a = some c → (L.τs.lookup a).isSome = true
  | .ADTType s Us =>
    (L.ds R).rich s Us = false → Us.isEmpty = true → (L.ds R) s = true → L.nm s [] = s
  | .RefinementType _ T _ => EkCompat L R T
  | .TupleType Ts => EkCompatL L R Ts
  | .SetType A => closedTy A = true ∧ EkCompat L R A
  | .MapType A B => closedTy A = true ∧ closedTy B = true ∧ EkCompat L R A ∧ EkCompat L R B
  | .SigmaType ps U => EkCompatP L R ps ∧ EkCompat L R U
  | _ => True
def EkCompatL (L : Link) (R : InputRead) : List Ty → Prop
  | [] => True
  | T :: Ts => EkCompat L R T ∧ EkCompatL L R Ts
def EkCompatP (L : Link) (R : InputRead) : List Param → Prop
  | [] => True
  | .Param _ T :: ps => EkCompat L R T ∧ EkCompatP L R ps
end

mutual
/-- `ekOf` using `L.ds R` matches `(L.sig R).kindAt` across all element/collection/ADT types. -/
theorem ekOf_kindAt_all {L : Link} {R : InputRead} :
    ∀ {T : Ty} {k : LK}, EkCompat L R T →
      ekOf L.τ (L.ds R) T = some k → (L.sig R).kindAt T = some k
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .RealType, _, _, h
  | .StringType, _, _, h | .CharType, _, _, h | .UnitType, _, _, h
  | .RoundingModeType, _, _, h => by
    simp only [ekOf, Option.some.injEq] at h; subst h; simp [kindAt_link_eq, kindOfTy]
  | .BVType s w, _, _, h => by
    simp only [ekOf] at h; split at h
    · cases h; simp [kindAt_link_eq, kindOfTy]
    · cases h
  | .FPType e s, _, _, h => by
    simp only [ekOf] at h; split at h
    · cases h; simp [kindAt_link_eq, kindOfTy]
    · cases h
  | .TypeParameter a, _, hc, h => by
    simp only [ekOf, Option.map_eq_some_iff] at h
    obtain ⟨c, hτ, rfl⟩ := h
    obtain ⟨s, hτs⟩ := Option.isSome_iff_exists.mp (hc c hτ)
    exact kindAt_wrap_link L R hτ hτs
  | .ADTType s Us, _, hc, h => by
    simp only [ekOf] at h
    cases hr : (L.ds R).rich s Us with
    | true =>
      simp only [hr, ite_true, Option.some.injEq] at h; subst h
      exact kindAt_adt_exact L R s Us
    | false =>
      simp only [hr, Bool.false_eq_true, ite_false] at h
      split at h
      · next hb =>
        cases h
        simp only [Bool.and_eq_true] at hb
        have hUs : Us = [] := List.isEmpty_iff.mp hb.1
        subst hUs
        have hnm := hc hr rfl hb.2
        simpa [erase_all, hnm] using kindAt_adt_exact L R s []
      · cases h
  | .RefinementType _ T _, _, hc, h => by
    rw [kindAt_ref_link]; exact ekOf_kindAt_all hc h
  | .TupleType Ts, _, hc, h => by
    simp only [ekOf, Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, rfl⟩ := h
    exact kindAt_tuple_link L R (ekOfs_kindsOfTys_all hc hks)
  | .SetType A, _, hc, h => by
    simp only [ekOf, Option.map_eq_some_iff] at h
    obtain ⟨kA', hkA, rfl⟩ := h
    rw [kindAt_set_link L R (ekOf_kindAt_all hc.2 hkA)]
    simp [closedErase, hc.1]
  | .MapType A B, _, hc, h => by
    simp only [ekOf] at h
    cases hkA : ekOf L.τ (L.ds R) A with
    | none => simp [hkA] at h
    | some kA' =>
      cases hkB : ekOf L.τ (L.ds R) B with
      | none => simp [hkA, hkB] at h
      | some kB' =>
        cases hf : countless (erase A) with
        | false => simp [hkA, hkB, hf] at h
        | true =>
          simp only [hkA, hkB, hf, Option.some.injEq] at h; subst h
          rw [kindAt_map_link L R (ekOf_kindAt_all hc.2.2.1 hkA) (ekOf_kindAt_all hc.2.2.2 hkB)]
          simp [closedErase, hc.1, hc.2.1]
  | .SigmaType ps U, _, hc, h => by
    simp only [ekOf, Option.map_eq_some_iff] at h
    obtain ⟨allKs, hps, rfl⟩ := h
    cases hU : ekOf L.τ (L.ds R) U with
    | none =>
      simp only [hU] at hps
      have : ∀ ps : List Param, ekPs L.τ (L.ds R) ps none = none := fun ps => by
        induction ps with
        | nil => rfl
        | cons p ps ih => cases p; simp [ekPs, ih]
      simp [this] at hps
    | some kU =>
      simp only [hU] at hps
      obtain ⟨ks, hks, rfl⟩ := ekPs_kindsOfPs_all hc.1 hps
      exact kindAt_sigma_link L R (ekOf_kindAt_all hc.2 hU) hks
  | .FunctionType _ _, _, _, h | .PiType _ _, _, _, h
  | .PropType, _, _, h | .BagType _, _, _, h => by simp [ekOf] at h

/-- `ekOfs` matches `kindsOfTys (L.sig R)`. -/
theorem ekOfs_kindsOfTys_all {L : Link} {R : InputRead} :
    ∀ {Ts : List Ty} {ks : List LK}, EkCompatL L R Ts →
      ekOfs L.τ (L.ds R) Ts = some ks → kindsOfTys (L.sig R) Ts = some ks
  | [], ks, _, h => by simp only [ekOfs, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, ks, hc, h => by
    simp only [ekOfs] at h
    cases hk : ekOf L.τ (L.ds R) T with
    | none => simp [hk] at h
    | some k0 =>
      cases hks : ekOfs L.τ (L.ds R) Ts with
      | none => simp [hk, hks] at h
      | some ks0 =>
        simp only [hk, hks, Option.some.injEq] at h; subst h
        have h1 : kindOfTy (L.sig R) T = some k0 := by
          rw [← kindAt_link_eq]; exact ekOf_kindAt_all hc.1 hk
        have h2 := ekOfs_kindsOfTys_all hc.2 hks
        simp [kindsOfTys, h1, h2]

/-- `ekPs` matches `kindsOfPs (L.sig R)` across parameter lists. -/
theorem ekPs_kindsOfPs_all {L : Link} {R : InputRead} :
    ∀ {ps : List Param} {tail allKs : List LK}, EkCompatP L R ps →
      ekPs L.τ (L.ds R) ps (some tail) = some allKs →
      ∃ ks, kindsOfPs (L.sig R) ps = some ks ∧ allKs = ks ++ tail
  | [], tail, allKs, _, h => by
    simp only [ekPs, Option.some.injEq] at h; exact ⟨[], rfl, h.symm⟩
  | .Param _ T :: ps, tail, allKs, hc, h => by
    simp only [ekPs] at h
    cases hk : ekOf L.τ (L.ds R) T with
    | none => simp [hk] at h
    | some k0 =>
      cases hks : ekPs L.τ (L.ds R) ps (some tail) with
      | none => simp [hk, hks] at h
      | some rest =>
        simp only [hk, hks, Option.some.injEq] at h; subst h
        have h1 : kindOfTy (L.sig R) T = some k0 := by
          rw [← kindAt_link_eq]; exact ekOf_kindAt_all hc.1 hk
        obtain ⟨ks, hks', rfl⟩ := ekPs_kindsOfPs_all hc.2 hks
        exact ⟨k0 :: ks, by simp [kindsOfPs, h1, hks'], rfl⟩
end

/-- `tabK` matches `(L.sig R).kindAt (.MapType A B)` for finite-tag maps. -/
theorem tabK_kindAt {L : Link} {R : InputRead} {A B : Ty} {k : LK}
    (hc : EkCompat L R (.MapType A B)) (h : tabK L.τ (L.ds R) A B = some k) :
    (L.sig R).kindAt (.MapType A B) = some k := by
  simp only [tabK] at h
  cases hkA : ekOf L.τ (L.ds R) A with
  | none => simp [hkA] at h
  | some kA' =>
    cases hkB : ekOf L.τ (L.ds R) B with
    | none => simp [hkA, hkB] at h
    | some kB' =>
      cases hf : finTag (erase A) with
      | false => simp [hkA, hkB, hf] at h
      | true =>
        simp only [hkA, hkB, hf, Option.some.injEq] at h; subst h
        rw [kindAt_map_link L R (ekOf_kindAt_all hc.2.2.1 hkA) (ekOf_kindAt_all hc.2.2.2 hkB)]
        simp [closedErase, hc.1, hc.2.1]

/-- `smKind` matches `(L.sig R).kindAt` for sets, maps (both `ekOf` and `tabK`), and rich ADTs. -/
theorem smKind_kindAt {L : Link} {R : InputRead} {T : Ty} {k : LK}
    (hc : EkCompat L R T) (h : smKind L.τ (L.ds R) T = some k) :
    (L.sig R).kindAt T = some k := by
  cases T with
  | SetType A => exact ekOf_kindAt_all hc h
  | MapType A B =>
    simp only [smKind] at h
    cases he : ekOf L.τ (L.ds R) (.MapType A B) with
    | some k' =>
      simp only [he, Option.some_or, Option.some.injEq] at h; subst h
      exact ekOf_kindAt_all hc he
    | none =>
      simp only [he, Option.none_or] at h
      exact tabK_kindAt hc h
  | ADTType s Us =>
    simp only [smKind] at h
    split at h
    · exact ekOf_kindAt_all hc h
    · cases h
  | _ => simp [smKind] at h

/-- Agreement of `L.compFn R` with `fnTyGraph (L.cg R)` across nested tuples and refinements. -/
mutual
def CompFnCompat (L : Link) (R : InputRead) : Ty → Prop
  | .RefinementType _ T _ => CompFnCompat L R T
  | .TupleType Ts => CompFnCompatL L R Ts
  | .FunctionType As W =>
    ∀ g, L.compFn R (.FunctionType As W) = some g →
      fnTyGraph (L.cg R) (erase (.FunctionType As W)) = some g
  | .PiType ps W =>
    ∀ g, L.compFn R (.PiType ps W) = some g →
      fnTyGraph (L.cg R) (erase (.PiType ps W)) = some g
  | _ => True
def CompFnCompatL (L : Link) (R : InputRead) : List Ty → Prop
  | [] => True
  | T :: Ts => CompFnCompat L R T ∧ CompFnCompatL L R Ts
end

mutual
/-- `compKind` using `L.compArg R` and `L.compFn R` matches `(L.sig R).kindAt` across all
component types: scalars, unsigned bit-vectors, refinements, ADTs, nested tuples, and function
values (`FunctionType` and `PiType`). -/
theorem compKind_kindAt {L : Link} {R : InputRead} :
    ∀ {T : Ty} {k : LK},
      CompFnCompat L R T →
      compKind (L.compArg R) (L.compFn R) T = some k → (L.sig R).kindAt T = some k
  | .IntegerType, _, _, h | .BooleanType, _, _, h | .RealType, _, _, h
  | .StringType, _, _, h => by
    simp only [compKind, Option.some.injEq] at h; subst h; simp [kindAt_link_eq, kindOfTy]
  | .BVType false w, _, _, h => by
    simp only [compKind, Option.some.injEq] at h; subst h; simp [kindAt_link_eq, kindOfTy]
  | .RefinementType _ T _, _, hc, h => by
    rw [kindAt_ref_link]
    exact compKind_kindAt hc h
  | .ADTType s Us, _, _, h => by
    simp only [compKind, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    obtain ⟨rfl, -, -⟩ := compArg_spec hi
    exact kindAt_adt_exact L R s Us
  | .TupleType Ts, _, hc, h => by
    simp only [compKind, Option.map_eq_some_iff] at h
    obtain ⟨ks, hks, rfl⟩ := h
    exact kindAt_tuple_link L R (compKinds_kindsOfTys hc hks)
  | .FunctionType As W, _, hc, h => by
    simp only [compKind, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    exact kindAt_fn_link L R (hc g hg)
  | .PiType ps W, _, hc, h => by
    simp only [compKind, Option.map_eq_some_iff] at h
    obtain ⟨g, hg, rfl⟩ := h
    exact kindAt_pi_link L R (hc g hg)
  | .BVType true _, _, _, h | .CharType, _, _, h | .UnitType, _, _, h
  | .FPType _ _, _, _, h | .RoundingModeType, _, _, h | .TypeParameter _, _, _, h
  | .SetType _, _, _, h | .MapType _ _, _, _, h | .SigmaType _ _, _, _, h
  | .PropType, _, _, h | .BagType _, _, _, h => by simp [compKind] at h

/-- `compKinds` matches `kindsOfTys (L.sig R)` when each component satisfies `CompFnCompat`. -/
theorem compKinds_kindsOfTys {L : Link} {R : InputRead} :
    ∀ {Ts : List Ty} {ks : List LK},
      CompFnCompatL L R Ts →
      compKinds (L.compArg R) (L.compFn R) Ts = some ks → kindsOfTys (L.sig R) Ts = some ks
  | [], ks, _, h => by simp only [compKinds, Option.some.injEq] at h; subst h; rfl
  | T :: Ts, ks, hc, h => by
    simp only [compKinds] at h
    cases hk : compKind (L.compArg R) (L.compFn R) T with
    | none => simp [hk] at h
    | some k0 =>
      cases hks : compKinds (L.compArg R) (L.compFn R) Ts with
      | none => simp [hk, hks] at h
      | some ks0 =>
        simp only [hk, hks, Option.some.injEq] at h; subst h
        have h1 : kindOfTy (L.sig R) T = some k0 := by
          rw [← kindAt_link_eq]
          exact compKind_kindAt hc.1 hk
        have h2 := compKinds_kindsOfTys hc.2 hks
        simp [kindsOfTys, h1, h2]
end

/-! ## All-types `CtxAt` (generalizing `ctxAt_plainVars`) -/

/-- A variable of a plain type (`plainVarTy`) satisfies `ctxAt` even under `L.ctxD`. -/
private theorem ctxD_plain_at {L : Link} {R : InputRead} {y : Id} {T : Ty}
    (hp : plainVarTy T = true) :
    ∃ e' k, bitsOf (some (L.ctxD R y T)) = some (e', k) ∧ (L.sig R).kindAt T = some k := by
  have hd : L.ctxD R y T = ctxOf y T := by cases T <;> simp_all [plainVarTy, Link.ctxD]
  rw [hd]
  cases T <;> simp_all [plainVarTy, ctxOf, isSignedTy, varKindOfTy, bitsOf,
    kindAt_link_eq, kindOfTy]
  next s w => cases s <;> simp

/-- Exact specification of variables `x` of type `T` in `R.vars`, matched with `y` in `L.ρ`,
whose lowering in `L.ctx R` is read at `(L.sig R).kindAt T` across all types. -/
def LinkVarExact (L : Link) (R : InputRead) (x : Id) (T : Ty) : Prop :=
  ∃ y, L.ρ.lookup x = some y ∧ R.vars.lookup x = some T ∧
    ((isFunArrow T = true ∧
        ∃ g, (match L.ψ.lookup x with
              | some g' => g' = g ∧ L.fnT.lookup g' = none
              | none => fnTyGraph (L.cg R) T = some g) ∧
             (L.sig R).kindAt T = some (.code g)) ∨
     (isFunArrow T = false ∧
        (match smKind L.τ (L.ds R) T with
         | some _ => EkCompat L R T
         | none =>
           match L.fk R T with
           | some k => L.ctxF y k = k ∧ KaCompat L R T
           | none =>
             match wrapTy L.τ T with
             | some (a, _) => (L.τs.lookup a).isSome = true
             | none =>
               match T with
               | .ADTType s Us =>
                 let i := L.nm s (erase_all Us)
                 (L.dataKind R i || L.fnSort R i && (!R.total || R.looseArgs || tysEqB (erase_all Us) Us)) = true ∧
                   L.instIs R i s Us = true
               | .RefinementType _ B _ =>
                 match baseTy B with
                 | .ADTType s Us =>
                   let i := L.nm s (erase_all Us)
                   L.dataKind R i = true ∧ L.instIs R i s Us = true
                 | _ => False
               | .TupleType Ts =>
                 match compKinds (L.compArg R) (L.compFn R) Ts with
                 | some _ => L.td.lookup y = none ∧ CompFnCompatL L R Ts
                 | none => False
               | _ => plainVarTy T = true))))

/-- Partial typing map of all variables satisfying `LinkVarExact`. -/
noncomputable def exactLinkVars (L : Link) (R : InputRead) (x : Id) : Option Ty :=
  open Classical in
  match R.vars.lookup x with
  | some T => if LinkVarExact L R x T then some T else none
  | none => none

/-- **All-types `CtxAt` (exact, zero fallback assumptions)**: every variable in `exactLinkVars L R`
is lowered by `L.ctx R` at `(L.sig R).kindAt T`. -/
theorem ctxAt_exactLinkVars {L : Link} {R : InputRead} :
    CtxAt (L.sig R) (exactLinkVars L R) (L.ctx R) := by
  intro x T hx
  unfold exactLinkVars at hx
  split at hx
  · next T0 hT0 =>
    split at hx
    · next hok =>
      cases hx
      obtain ⟨y, hy, -, hcases⟩ := hok
      unfold Link.ctx
      rw [hy, hT0]
      rcases hcases with ⟨hf, g, hψ, hK⟩ | ⟨hf, hrest⟩
      · simp only [hf, ite_true]
        cases hp : L.ψ.lookup x with
        | some g' =>
          simp only [hp] at hψ
          obtain ⟨rfl, hfn⟩ := hψ
          refine ⟨(.Variable y, .code g'), .Variable y, .code g', by simp [hfn],
            bitsOf_kindAt hK, hK⟩
        | none =>
          simp only [hp] at hψ
          refine ⟨(.Variable y, .code g), .Variable y, .code g, by simp [hψ],
            bitsOf_kindAt hK, hK⟩
      · simp only [hf, Bool.false_eq_true, ite_false]
        cases hs : smKind L.τ (L.ds R) T with
        | some k =>
          simp only [hs] at hrest
          have hK := smKind_kindAt hrest hs
          exact ⟨(.Variable y, k), .Variable y, k, rfl, bitsOf_kindAt hK, hK⟩
        | none =>
          simp only [hs] at hrest
          cases hk : L.fk R T with
          | some k =>
            simp only [hk] at hrest
            obtain ⟨hcf, hkc⟩ := hrest
            have hka : kA L.τ L.kfdom L.nmE (L.cgFn R) T = some k := by
              simp only [Link.fk, Link.fnK] at hk
              split at hk
              · split at hk
                · exact (Option.filter_eq_some_iff.mp hk).1
                · cases hk
              · cases hk
            have hK := kA_kindAt_all hkc hka
            exact ⟨(.Variable y, k), .Variable y, k, by simp [hcf], bitsOf_kindAt hK, hK⟩
          | none =>
            simp only [hk] at hrest
            cases hw : wrapTy L.τ T with
            | some p =>
              simp only [hw] at hrest
              cases T with
              | TypeParameter a =>
                simp only [wrapTy, Option.map_eq_some_iff] at hw
                obtain ⟨c, hτ, hp⟩ := hw
                cases hp
                obtain ⟨s, hτs⟩ := Option.isSome_iff_exists.mp hrest
                have hK := kindAt_wrap_link L R hτ hτs
                exact ⟨(.Variable y, .wrap (a, c)), .Variable y, .wrap (a, c), rfl,
                  bitsOf_kindAt hK, hK⟩
              | _ => simp [wrapTy] at hw
            | none =>
              simp only [hw] at hrest
              cases T with
              | ADTType s Us =>
                obtain ⟨h1, h2⟩ := hrest
                have hd : L.ctxD R y (.ADTType s Us) = (.Variable y, .data (L.nm s (erase_all Us))) := by
                  simp [Link.ctxD, h1, h2]
                have hK := kindAt_adt_exact L R s Us
                exact ⟨(.Variable y, .data (L.nm s (erase_all Us))), .Variable y,
                  .data (L.nm s (erase_all Us)), by simp [hd], bitsOf_kindAt hK, hK⟩
              | RefinementType z B p =>
                cases hB : baseTy B with
                | ADTType s Us =>
                  simp only [hB] at hrest
                  obtain ⟨h1, h2⟩ := hrest
                  have hd : L.ctxD R y (.RefinementType z B p) =
                      (.Variable y, .data (L.nm s (erase_all Us))) := by
                    simp [Link.ctxD, hB, h1, h2]
                  have hK : (L.sig R).kindAt (.RefinementType z B p) =
                      some (.data (L.nm s (erase_all Us))) := by
                    rw [kindAt_ref_link, ← kindAt_baseTy_link L R B, hB]
                    exact kindAt_adt_exact L R s Us
                  exact ⟨(.Variable y, .data (L.nm s (erase_all Us))), .Variable y,
                    .data (L.nm s (erase_all Us)), by simp [hd], bitsOf_kindAt hK, hK⟩
                | _ => simp [hB] at hrest
              | TupleType Ts =>
                cases hck : compKinds (L.compArg R) (L.compFn R) Ts with
                | some ks =>
                  simp only [hck] at hrest
                  obtain ⟨htd, hcg⟩ := hrest
                  have hd : L.ctxD R y (.TupleType Ts) = (.Variable y, .tuple ks) := by
                    simp [Link.ctxD, hck, htd]
                  have hK := kindAt_tuple_link L R (compKinds_kindsOfTys hcg hck)
                  exact ⟨(.Variable y, .tuple ks), .Variable y, .tuple ks, by simp [hd],
                    bitsOf_kindAt hK, hK⟩
                | none => simp [hck] at hrest
              | _ =>
                obtain ⟨e', k, hb, hK⟩ := ctxD_plain_at (L := L) (R := R) (y := y) hrest
                exact ⟨L.ctxD R y _, e', k, rfl, hb, hK⟩
    · cases hx
  · cases hx

/-- Extending a `CtxAt` context with any variable bound to its exact kind. -/
theorem ctxAt_bind_link {L : Link} {R : InputRead} {Δ : Id → Option Ty}
    {Γ : Id → Option (Expr × LK)} (hΓ : CtxAt (L.sig R) Δ Γ)
    {x : Id} {T : Ty} {e' : Expr} {k : LK} (hk : (L.sig R).kindAt T = some k) :
    CtxAt (L.sig R) (bindTy Δ x T) (bindCtx Γ x (some (e', k))) :=
  ctxAt_bind hΓ hk

/-- Monotonicity of `CtxAt`: shrinking the typing domain preserves `CtxAt`. -/
theorem ctxAt_mono {S : LSig} {Δ₁ Δ₂ : Id → Option Ty} {Γ : Id → Option (Expr × LK)}
    (h : ∀ x T, Δ₁ x = some T → Δ₂ x = some T) (hΓ : CtxAt S Δ₂ Γ) : CtxAt S Δ₁ Γ :=
  fun x T hx => hΓ x T (h x T hx)

/-- Combining two `CtxAt` typing domains into their left-biased union. -/
theorem ctxAt_or {S : LSig} {Δ₁ Δ₂ : Id → Option Ty} {Γ : Id → Option (Expr × LK)}
    (h₁ : CtxAt S Δ₁ Γ) (h₂ : CtxAt S Δ₂ Γ) :
    CtxAt S (fun x => (Δ₁ x).or (Δ₂ x)) Γ := by
  intro x T hx
  cases h : Δ₁ x with
  | some T1 =>
    simp only [h, Option.some_or, Option.some.injEq] at hx; subst hx
    exact h₁ x T1 h
  | none =>
    simp only [h, Option.none_or] at hx
    exact h₂ x T hx

/-- Every variable in `L.plainVars R` is in `exactLinkVars L R`. -/
theorem exactLinkVars_of_plainVars {L : Link} {R : InputRead} {x : Id} {T : Ty}
    (h : L.plainVars R x = some T) : exactLinkVars L R x = some T := by
  unfold Link.plainVars at h
  split at h
  · next y T0 hy hT0 =>
    split at h
    · next hp =>
      cases h
      have hf : isFunArrow T = false := by cases T <;> simp_all [plainVarTy, isFunArrow]
      have hs : smKind L.τ (L.ds R) T = none := by cases T <;> simp_all [plainVarTy, smKind]
      have hw : wrapTy L.τ T = none := by cases T <;> simp_all [plainVarTy, wrapTy]
      have hok : LinkVarExact L R x T := by
        refine ⟨y, hy, hT0, .inr ⟨hf, ?_⟩⟩
        rw [hs]
        cases hk : L.fk R T with
        | some k =>
          have hka : kA L.τ L.kfdom L.nmE (L.cgFn R) T = some k := by
            simp only [Link.fk, Link.fnK] at hk
            split at hk
            · split at hk
              · exact (Option.filter_eq_some_iff.mp hk).1
              · cases hk
            · cases hk
          have hc : L.ctxF y k = k := by
            cases k
            case tuple ks =>
              exfalso
              have hK := kA_plain (S := L.sig R) hp hka
              cases T <;> simp_all [plainVarTy, kindAt_link_eq, kindOfTy]
              next s w => cases s <;> simp_all
            all_goals (unfold Link.ctxF; split <;> simp_all)
          exact ⟨hc, by cases T <;> simp_all [plainVarTy, KaCompat]⟩
        | none =>
          rw [hw]
          cases T <;> simp_all [plainVarTy]
      simp [exactLinkVars, hT0, hok]
    · cases h
  · cases h

/-- `exactLinkVars` covers every variable of `plainVarTy` and every variable satisfying `LinkVarExact`. -/
theorem ctxAt_exactLinkVars_or_plain {L : Link} {R : InputRead} :
    CtxAt (L.sig R) (fun x => (L.plainVars R x).or (exactLinkVars L R x)) (L.ctx R) :=
  ctxAt_or ctxAt_plainVars ctxAt_exactLinkVars

/-! ## Complete `LSig` naming for calls, typings, lambdas, ADTs, collections, and FP -/

/-- `(L.sig R).funs` names any function (monomorphic or polymorphic instance) matched in `L.nameAt`,
`L.φ`, and `R.sigs`. -/
theorem funs_link {L : Link} {R : InputRead} {f h g : Id} {o : Option (List Ty)}
    {ks : List LK} {k : LK}
    (hn : L.nameAt f o = some h) (hφ : L.φ.lookup h = some g) (hs : R.sigs.lookup f = some (ks, k)) :
    (L.sig R).funs f o =
      some (g, L.fpKinds h (L.kindsAt R h ks k).1, L.fpResult h ks (L.kindsAt R h ks k).2) := by
  simp [Link.sig, hn, hφ, hs]

/-- `(L.sig R).funAt` names any function call at type arguments `tps` when `f` has no generic
instance override and matches at `some tps` (since `S.tenv = absTys _`). -/
theorem funAt_generic_link {L : Link} {R : InputRead} {f h g : Id} {tps : List Ty}
    {ks : List LK} {k : LK}
    (hnone : L.nameAt f none = none)
    (hn : L.nameAt f (some tps) = some h)
    (hb : boundTys (L.sig R).tenv tps = true)
    (hφ : L.φ.lookup h = some g) (hs : R.sigs.lookup f = some (ks, k)) :
    (L.sig R).funAt f tps =
      some (g, L.fpKinds h (L.kindsAt R h ks k).1, L.fpResult h ks (L.kindsAt R h ks k).2) := by
  have hmap : tps.map (tyAt (L.sig R).tenv) = tps := by
    have aux : ∀ ts : List Ty, ts.map (tyAt (L.sig R).tenv) = ts := by
      intro ts
      induction ts with
      | nil => rfl
      | cons t ts ih =>
        have ht : tyAt (L.sig R).tenv t = t := by
          simp only [tyAt, Link.sig, instTy_absTys]
        simp [ht, ih]
    exact aux tps
  have hf_none : (L.sig R).funs f none = none := by simp [Link.sig, hnone]
  have hf_some : (L.sig R).funs f (some tps) =
      some (g, L.fpKinds h (L.kindsAt R h ks k).1, L.fpResult h ks (L.kindsAt R h ks k).2) :=
    funs_link hn hφ hs
  simp [LSig.funAt, hf_none, tysAtB, hmap, hb, tysEqB, tysBeq_refl, hf_some]

/-- `(L.sig R).invFuns` names functions in `L.ri`. -/
theorem invFuns_link {L : Link} {R : InputRead} {f h g : Id} {o : Option (List Ty)}
    {ks : List LK} {k : LK}
    (hn : L.nameAt f o = some h) (hri : L.ri.contains h = true)
    (hφ : L.φ.lookup h = some g) (hs : R.sigs.lookup f = some (ks, k)) :
    (L.sig R).invFuns f o =
      some (g, L.fpKinds h (L.kindsAt R h ks k).1, L.fpResult h ks (L.kindsAt R h ks k).2) := by
  simp [Link.sig, hn, hri, hφ, hs]

/-- `(L.sig R).rfuns` names functions in `L.rf`. -/
theorem rfuns_link {L : Link} {R : InputRead} {f h g : Id} {o : Option (List Ty)}
    {ks : List LK} {k : LK}
    (hn : L.nameAt f o = some h) (hrf : L.rf.contains h = true)
    (hφ : L.φ.lookup h = some g) (hs : R.sigs.lookup f = some (ks, k)) :
    (L.sig R).rfuns f o =
      some (g, L.fpKinds h (L.kindsAt R h ks k).1, L.fpResult h ks (L.kindsAt R h ks k).2) := by
  simp [Link.sig, hn, hrf, hφ, hs]

/-- `(L.sig R).apps` names every application dispatcher not in `L.na`. -/
theorem apps_link {L : Link} {R : InputRead} {g : Id} {T : Ty} {ks : List LK} {k : LK}
    (hna : L.na.contains g = false) (ha : L.appTy R g = some T)
    (hfk : funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R) T = some (ks, k)) :
    (L.sig R).apps g = some (ks, ((L.resCode g).map LK.code).getD k) := by
  simp [Link.sig, hna, ha, hfk]

/-- `(L.sig R).unints` names every monomorphic uninterpreted function. -/
theorem unints_link {L : Link} {R : InputRead} {f c g : Id}
    (hυ : L.υ.lookup f = some c) (hψ : L.ψ.lookup f = some g) (hp : L.plainFn f = true) :
    (L.sig R).unints f = some (c, g) := by
  simp [Link.sig, hυ, hψ, hp]

/-- `(L.sig R).unintsT` names every polymorphic uninterpreted function instance. -/
theorem unintsT_link {L : Link} {R : InputRead} {f h c g : Id} {θ : List Ty}
    (hu : L.ukey f θ = some h) (hυ : L.υ.lookup h = some c) (hψ : L.ψ.lookup h = some g) :
    (L.sig R).unintsT f θ = some (c, g) := by
  simp [Link.sig, hu, hυ, hψ]

/-- `(L.sig R).unintAt` names every erased polymorphic uninterpreted function call. -/
theorem unintAt_link {L : Link} {R : InputRead} {f h c g : Id} {tps : List Ty}
    (hb : boundTys (L.sig R).tenv tps = true)
    (her : erase_all tps = tps)
    (hu : L.ukey f tps = some h) (hυ : L.υ.lookup h = some c) (hψ : L.ψ.lookup h = some g) :
    (L.sig R).unintAt f tps = some (c, g) := by
  have hmap : tps.map (tyAt (L.sig R).tenv) = tps := map_tyAt_absTys _ tps
  simp [LSig.unintAt, tysAtB, hmap, hb, tysEqB, Inox.tysBeq_refl, her, unintsT_link hu hυ hψ]

/-- `(L.sig R).gfuns` names generic functions matching `gfInfo`. -/
theorem gfuns_link_gf {L : Link} {R : InputRead} {f g : Id} {x : Id} {Ts : List Ty} {U : Ty}
    (hgf : L.gf.lookup f = some g) (hi : gfInfo R f = some (x, Ts, U)) :
    (L.sig R).gfuns f = some (g, Ts.map primK, primK (baseTy U)) := by
  simp [Link.sig, hgf, hi]

/-- `(L.sig R).gfuns` names generic functions matching `giInfo` when `gfInfo` is absent. -/
theorem gfuns_link_gi {L : Link} {R : InputRead} {f g x : Id} {Ts : List Ty} {U : Ty}
    {ks : List LK} {k : LK}
    (hgf : L.gf.lookup f = some g) (hnone : gfInfo R f = none) (hi : giInfo R f = some (x, Ts, U))
    (hfk : funKinds L.τ (L.ds R) L.fg (L.cg R) (L.resData R) (.FunctionType Ts U) = some (ks, k)) :
    (L.sig R).gfuns f = some (g, ks, k) := by
  simp [Link.sig, hgf, hnone, hi, hfk]

/-- `(L.sig R).lemmas` names every lemma function when `R.propAsm = true`. -/
theorem lemmas_link {L : Link} {R : InputRead} {f g : Id} {ks : List LK} {k : LK}
    (hp : R.propAsm = true) (hl : L.lem.lookup f = some g) (hs : R.sigs.lookup f = some (ks, k)) :
    (L.sig R).lemmas f = some (g, ks) := by
  simp [Link.sig, hp, hl, hs]

/-- `(L.sig R).typs` accepts every typing symbol present in `L.tysAll`. -/
theorem typs_link {L : Link} {R : InputRead} {t : Id} {p : Id × LK × Ty}
    (hm : p ∈ L.tysAll) (ht : p.1 = t) : (L.sig R).typs t = true := by
  simp only [Link.sig, List.any_eq_true, beq_iff_eq]
  exact ⟨p, hm, ht⟩

/-- `(L.sig R).holdsP` holds of any proposition of `closedTrue` without quotients. -/
theorem holdsP_link {L : Link} {R : InputRead} {p : Expr}
    (hq : L.quots = none) (hc : closedTrue R.funs R.ctors R.sorts p = true) :
    (L.sig R).holdsP p = true := by
  simp [Link.sig, hq, hc]

/-- `(L.sig R).lams` names every typed lambda in `L.lm`. -/
theorem lams_lm_link {L : Link} {R : InputRead} {c h : Id} {ps : List Param} {b : Expr}
    (hm : L.lm.lookup c = some (ps, b, h)) :
    (L.sig R).lams c = some (ps, b, .fn h ps.length) := by
  simp [Link.sig, hm]

/-- `(L.sig R).lams` names every code lambda in `L.lc` (when absent from `L.lm`). -/
theorem lams_lc_link {L : Link} {R : InputRead} {c h : Id} {ps : List Param} {b : Expr}
    (hnm : L.lm.lookup c = none) (hc : L.lc.lookup c = some (ps, b, h)) :
    (L.sig R).lams c = some (ps, b, .code h) := by
  simp [Link.sig, hnm, hc]

/-- `(L.sig R).lams` names every lifted lambda in `L.lf` (when absent from `L.lm` and `L.lc`). -/
theorem lams_lf_link {L : Link} {R : InputRead} {c h : Id} {ps : List Param} {b : Expr}
    (hnm : L.lm.lookup c = none) (hnc : L.lc.lookup c = none)
    (hf : L.lf.lookup c = some (ps, b, h)) :
    (L.sig R).lams c = some (ps, b, .code h) := by
  simp [Link.sig, hnm, hnc, hf]

/-- `(L.sig R).lamOf` accepts any lambda expression registered in `L.lm`, `L.lc`, or `L.lf`
with no wrapping `lets` (`lamDefs = []`) and unchanged by `unitS`. -/
theorem lamOf_direct_link {L : Link} {R : InputRead} {c : Id} {ps : List Param} {b : Expr} {k : LK}
    (hl : (L.sig R).lams c = some (ps, b, k))
    (hd : L.ld.lookup c = none)
    (hu : Inox.TypeSubst.esubst Inox.TypeSubst.unitS (.Lambda ps b) = .Lambda ps b) :
    (L.sig R).lamOf c (.Lambda ps b) = some k := by
  simp only [LSig.lamOf, hl, Option.bind_some]
  have hdefs : (L.sig R).lamDefs c = [] := by simp [Link.sig, hd]
  have heq : exprEq 1000 (.Lambda ps b) (letsE [] (.Lambda ps b)) = true := by
    simp [letsE, exprEq_refl]
  have heq_u : exprEq 1000 (Inox.TypeSubst.esubst Inox.TypeSubst.unitS (.Lambda ps b))
      (.Lambda ps b) = true := by
    rw [hu]; exact exprEq_refl _
  simp [hdefs, heq, heq_u]

/-- `(L.sig R).lamArgs` returns the captured arguments recorded in `L.la`. -/
theorem lamArgs_link {L : Link} {R : InputRead} {c : Id} {args : List (Id × LK)}
    (ha : L.la.lookup c = some args) : (L.sig R).lamArgs c = args := by
  simp [Link.sig, ha]

/-- `(L.sig R).lamKind` gives `.fn g n` for a captured function value with `fnT.lookup g = some n`. -/
theorem lamKind_cap_fn_link {L : Link} {R : InputRead} {c x g : Id} {n : Nat}
    (hc : L.capG R c x = some g) (hf : L.fnT.lookup g = some n) :
    (L.sig R).lamKind c x = .fn g n := by
  simp [Link.sig, hc, hf]

/-- `(L.sig R).lamKind` gives `.code g` for a captured function value without `fnT`. -/
theorem lamKind_cap_code_link {L : Link} {R : InputRead} {c x g : Id}
    (hc : L.capG R c x = some g) (hf : L.fnT.lookup g = none) :
    (L.sig R).lamKind c x = .code g := by
  simp [Link.sig, hc, hf]

/-- `(L.sig R).ctors` is `L.ctorAt R`. -/
theorem ctors_link (L : Link) (R : InputRead) (c : Id) (θ : List Ty) :
    (L.sig R).ctors c θ = L.ctorAt R c θ := rfl

/-- `(L.sig R).builds` holds for every constructor when the link has no quotients. -/
theorem builds_noQuots {L : Link} {R : InputRead} (hq : L.quots = none) (c : Id) :
    (L.sig R).builds c = true := by
  simp [Link.sig, hq]

/-- `(L.sig R).builds` holds for every plain constructor even with quotients. -/
theorem builds_plain {L : Link} {R : InputRead} {c : Id} (hp : ctorPlainB R.ctors c = true) :
    (L.sig R).builds c = true := by
  simp [Link.sig, hp]

/-- `(L.sig R).ctorAt` names any constructor of a multi-instance sort in a link without quotients. -/
theorem ctorAt_multiInst {L : Link} {R : InputRead} {c c0 s c' : Id} {fs : List Param}
    {tps : List Ty} (hq : L.quots = none)
    (hlc : lookup_ctor R.ctors c = .Ok (.Constructor c0 s fs))
    (hno : L.oneInst s = false)
    (hb : boundTys (L.sig R).tenv tps = true)
    (hκ : L.κ.lookup (c, L.nm s (erase_all tps)) = some c') :
    (L.sig R).ctorAt c tps = some c' := by
  have hmap : tps.map (tyAt (L.sig R).tenv) = tps := map_tyAt_absTys _ tps
  have hq' : (L.sig R).quots c = false := by simp [Link.sig, hq]
  have hb' : (L.sig R).builds c = true := builds_noQuots hq c
  have h1 : (L.sig R).ctors1 c = none := by simp [Link.sig, hlc, hno]
  have h2 : (L.sig R).ctors c (erase_all tps) = some c' := by simp [Link.sig, Link.ctorAt, hlc, hκ]
  simp [LSig.ctorAt, hq', hb', h1, hb, hmap, h2]

/-- `(L.sig R).wraps` names every type parameter present in both `L.τ` and `L.τs`. -/
theorem wraps_link {L : Link} {R : InputRead} {a c s : Id}
    (hτ : L.τ.lookup a = some c) (hτs : L.τs.lookup a = some s) :
    (L.sig R).wraps a = some (c, s) := by
  simp [Link.sig, hτ, hτs]

/-- `(L.sig R).consts` holds for every map constant recorded in `L.cs`. -/
theorem consts_link {L : Link} {R : InputRead} {g : Id} {p : Id × Ty × Ty}
    (hm : p ∈ L.cs) (hg : p.1 = g) : (L.sig R).consts g = true := by
  simp only [Link.sig, List.any_eq_true, beq_iff_eq]
  exact ⟨p, hm, hg⟩

/-- `(L.sig R).constOf` finds the constant map matching `lowTy K` and `lowTy V`. -/
theorem constOf_link {L : Link} {R : InputRead} {K V : Ty} {g : Id} {p : Id × Ty × Ty}
    (hf : L.cs.find? (fun p => tyEq 100 p.2.1 (lowTy L.τs L.μ K) &&
      tyEq 100 p.2.2 (lowTy L.τs L.μ V)) = some p) (hg : p.1 = g) :
    (L.sig R).constOf K V = some g := by
  simp [Link.sig, hf, hg]

/-- `(L.sig R).fps` returns the FP operation matched by `g`. -/
theorem fps_link {L : Link} {R : InputRead} {g : Id} {o : FpFn}
    (hf : L.fps.find? (·.1 == g) = some (g, o)) :
    (L.sig R).fps g = some o := by
  simp [Link.sig, hf]

/-- `(L.sig R).fpLookup` finds any floating-point helper uniquely matched in `L.fps`. -/
theorem fpLookup_link {L : Link} {R : InputRead} {g : Id} {o o' : FpFn}
    (hf : L.fps.find? (fun p => fpFnEqB p.2 o) = some (g, o'))
    (hg : L.fps.find? (·.1 == g) = some (g, o'))
    (heq : fpFnEqB o o' = true) :
    fpLookup (L.sig R) o = some g := by
  simp [fpLookup, Link.sig, hf, hg, heq]

/-- `(L.sig R).eqSorts` holds for every sort in `L.eqList R`. -/
theorem eqSorts_link {L : Link} {R : InputRead} {s : Id} (h : s ∈ L.eqList R) :
    (L.sig R).eqSorts s = true := by
  simp only [Link.sig]; exact List.contains_iff_mem.mpr h

/-- `(L.sig R).clSorts` holds for every sort in `L.eqList R` or `L.clList R`. -/
theorem clSorts_link {L : Link} {R : InputRead} {s : Id}
    (h : s ∈ L.eqList R ∨ s ∈ L.clList R) : (L.sig R).clSorts s = true := by
  simp only [Link.sig, Bool.or_eq_true, List.contains_iff_mem]; exact h

/-- `(L.sig R).injSorts` holds for every sort in `L.injList R`. -/
theorem injSorts_link {L : Link} {R : InputRead} {s : Id} (h : s ∈ L.injList R) :
    (L.sig R).injSorts s = true := by
  simp only [Link.sig]; exact List.contains_iff_mem.mpr h

/-- `(L.sig R).quotf` is false when the link has no quotients. -/
theorem quotf_noQuots {L : Link} {R : InputRead} (hq : L.quots = none) (f : Id) :
    (L.sig R).quotf f = false := by
  simp [Link.sig, hq]

/-- `(L.sig R).quots` is false when the link has no quotients. -/
theorem quots_noQuots {L : Link} {R : InputRead} (hq : L.quots = none) (c : Id) :
    (L.sig R).quots c = false := by
  simp [Link.sig, hq]

/-- `(L.sig R).absAt` is `none` when the link has no quotients. -/
theorem absAt_noQuots {L : Link} {R : InputRead} (hq : L.quots = none) (c : Id) (tps : List Ty) :
    (L.sig R).absAt c tps = none := by
  simp [LSig.absAt, Link.sig, hq]

/-! ## Quantifiers, freshness, and lowering completeness across all types -/

/-- `ParamKinds` holds for any parameter list whose types all have `kindAt` entries in `L.sig R`. -/
theorem paramKinds_of_kindAt {S : LSig} :
    ∀ {ps : List Param} {ks : List LK},
      ps.length = ks.length →
      (∀ (i : Nat) (h : i < ps.length) (h' : i < ks.length),
        match ps[i] with
        | .Param _ T => S.kindAt T = some ks[i]) →
      ParamKinds S ps ks
  | [], [], _, _ => trivial
  | .Param _ T :: ps, k :: ks, hl, h =>
    ⟨h 0 (by simp) (by simp),
     paramKinds_of_kindAt (by simpa using hl) fun i h1 h2 => h (i + 1) (by simpa using h1) (by simpa using h2)⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- `FreshOut Q [] (L.ctx R)` holds whenever no variable bound by `L.ctx R` contains a free
occurrence of any name in `Q`. -/
theorem freshOut_link_of_vars {L : Link} {R : InputRead} {Q : Id → Prop}
    (h : ∀ x y k, L.ctx R x = some (.Variable y, k) → ¬ Q y)
    (hs : ∀ x y k, L.ctx R x = some (.BVUnsignedToSigned (.Variable y), k) → ¬ Q y) :
    FreshOut Q [] (L.ctx R) := by
  intro z a k hz x hx _
  by_cases ha : ∃ y, a = .Variable y
  · obtain ⟨y, rfl⟩ := ha
    have hne : x ≠ y := fun e => h z y k hz (e ▸ hx)
    simp [occurs_free, hne]
  · by_cases hs' : ∃ y, a = .BVUnsignedToSigned (.Variable y)
    · obtain ⟨y, rfl⟩ := hs'
      have hne : x ≠ y := fun e => hs z y k hz (e ▸ hx)
      simp [occurs_free, hne]
    · -- Any expression produced by `Link.ctx` is either `.Variable y` or `.BVUnsignedToSigned (.Variable y)`.
      unfold Link.ctx at hz
      split at hz
      · next y T hy hT =>
        split at hz
        · split at hz
          · cases hz; exact absurd ⟨y, rfl⟩ ha
          · simp only [Option.map_eq_some_iff] at hz
            obtain ⟨_, _, hz⟩ := hz; cases hz; exact absurd ⟨y, rfl⟩ ha
        · split at hz
          · cases hz; exact absurd ⟨y, rfl⟩ ha
          · split at hz
            · cases hz; exact absurd ⟨y, rfl⟩ ha
            · split at hz
              · cases hz; exact absurd ⟨y, rfl⟩ ha
              · cases hz
                rcases ctxD_cases L R y T with hd | ⟨_, _, _, _, _, _, hd⟩ |
                    ⟨_, _, _, _, _, _, hd⟩ | ⟨_, _, _, _, _, _, _, _, _, hd⟩ |
                    ⟨_, _, _, _, _, _, _, hd⟩
                · rw [hd] at hs' ha
                  unfold ctxOf at hs' ha
                  split at hs'
                  · exact absurd ⟨y, rfl⟩ hs'
                  · exact absurd ⟨y, rfl⟩ ha
                · rw [hd] at ha; exact absurd ⟨y, rfl⟩ ha
                · rw [hd] at ha; exact absurd ⟨y, rfl⟩ ha
                · rw [hd] at ha; exact absurd ⟨y, rfl⟩ ha
                · rw [hd] at ha; exact absurd ⟨y, rfl⟩ ha
      · cases hz

/-- **Lowering accepts every well-typed expression under `L.sig R` and `L.ctx R`**, across all
types in `exactLinkVars L R` (and `L.plainVars R`). -/
theorem lower_accepts_link {L : Link} {R : InputRead} {e : Expr} {T : Ty}
    (h : WT (L.sig R) L.lamCode (fun x => (L.plainVars R x).or (exactLinkVars L R x)) e T) :
    Acc (L.sig R) L.lamCode (lower (L.sig R) L.lamCode)
      (fun x => (L.plainVars R x).or (exactLinkVars L R x)) e T :=
  lower_accepts h

/-- **Lowering accepts every well-formed proposition under `L.sig R` and `L.ctx R`**, across all
types in `exactLinkVars L R` (and `L.plainVars R`). -/
theorem lower_accepts_prop_link {L : Link} {R : InputRead} {Q : Id → Prop} {B : List Id} {e : Expr}
    (h : WP (L.sig R) L.lamCode Q (fun x => (L.plainVars R x).or (exactLinkVars L R x)) B e) :
    LwP (L.sig R) L.lamCode Q (fun x => (L.plainVars R x).or (exactLinkVars L R x)) B e :=
  lower_accepts_prop h

/-- **All-types `qArms_of_typed`**: generalizes `Inox.Joined.qArms_of_typed` from `plainVarTy` to
all types covered by `L.plainVars R` and `exactLinkVars L R`. -/
theorem qArms_of_typed_link [ByResults] {R : InputRead} {r : TermSteps} {L : Link} {q' c : Expr}
    {cs : List Expr} {Q : Id → Prop}
    (hin : lowerInputs R = c :: cs)
    (hc : HCP (L.sig R) L.lamCode (Link.binders (R.final.headD (.BooleanLiteral true)) q')
      (boolExpr R.funs) Q (fun x => (L.plainVars R x).or (exactLinkVars L R x)) [] c)
    (hg : ∀ p ∈ typings R ++ cs,
      WT (L.sig R) L.lamCode (fun x => (L.plainVars R x).or (exactLinkVars L R x)) p .BooleanType)
    (hf : FreshOut Q [] (L.ctx R)) :
    ∃ N, N ≤ 1000 →
      (∀ c', Inox.Lowered.lowerC (L.sig R) L.lamCode (lowM R r L) (lowerRf R L (lowM R r L) q')
        (lowerRc R L (lowM R r L) q') (Link.binders (R.final.headD (.BooleanLiteral true)) q')
        (boolExpr R.funs) (fun qs Γ => wctxK (L.witDK R) Γ (L.wits R) L.ω qs) 1000 (L.ctx R)
        (typings R) (lowerInputs R) = some c' → lamSub L q' = c') →
      qArms R r L q' = true :=
  qArms_of_typed hin hc hg ctxAt_exactLinkVars_or_plain hf

end Inox.Rules.Coverage
