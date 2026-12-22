/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Input
import Inox.BagInput.Typed

/-!
# The input with bags and its encoding: the definitions of both programs

`Coverage.encoded` assumes that the programs of the input with bags and of the encoded input define
the constructors, the sorts, the functions and the uninterpreted functions of the signature of the
coverage as it reads them (`Inox.Encoded.Base`, `Coverage.FunsIn`). The checks of this file decide
these hypotheses of the programs of two inputs that are read (`InputRead.program`):

* `ctorsIn` and `sortsIn`: each constructor and each sort of the signature is one of the program,
  with the same fields (`ctors_of`, `pctors_of`, `sorts_of`);
* `funsCheck`: each function of the signature is defined in the input with its body in the
  coverage, and in the encoded input with its encoded body; the types of the elements of bags in
  its body resolve to those of the elements, where its type parameters are bound to types that
  resolve to the types it is called at (`resolvesTo`); each uninterpreted function is interpreted
  in both programs at these types, with bodies that the encoder relates (`funsIn_of`).
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Encoded Inox.Input Inox.Joined

/-! ## Constructors and sorts -/

/-- The program of `R` has the constructor `c` of the sort `s`, with fields named as `fs`, of a sort
without an invariant nor an equality (`Inox.Encoded.CtorIn`). -/
def ctorIn (R : InputRead) (c s : Id) (fs : List (Id × Kind)) : Bool :=
  match lookup_ctor R.ctors c, lookup_sort R.sorts s with
  | .Ok (.Constructor c' s' params), .Ok (.Sort s'' _ none none) =>
    decide (c' = c) && decide (s' = s) && decide (s'' = s) &&
      decide (paramNames params = fs.map Prod.fst)
  | _, _ => false

theorem ctorIn_sound {R : InputRead} {c s : Id} {fs : List (Id × Kind)}
    (h : ctorIn R c s fs = true) : CtorIn c s fs R.program := by
  unfold ctorIn at h
  split at h
  · next c' s' params s'' tps hc hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩ := h
    exact ⟨params, tps, hc, hp, hs⟩
  · cases h

/-- Each constructor of the signature, with or without type parameters, is one of the program of
`R` (`ctorIn`). -/
def ctorsIn (S : CSig) (R : InputRead) : Bool :=
  S.ctors.all (fun (c, s, fs) => ctorIn R c s fs) && S.pctors.all fun (c, s, fs) => ctorIn R c s fs

theorem ctors_of {S : CSig} {R : InputRead} (h : ctorsIn S R = true) :
    ∀ c s fs, S.sig.ctors c = some (s, fs) → CtorIn c s fs R.program := by
  intro c s fs hc
  simp only [ctorsIn, Bool.and_eq_true] at h
  exact ctorIn_sound (List.all_eq_true.1 h.1 _ (mem_of_lookup hc))

theorem pctors_of {S : CSig} {R : InputRead} (h : ctorsIn S R = true) :
    ∀ c s fs, S.sig.pctors c = some (s, fs) → CtorIn c s fs R.program := by
  intro c s fs hc
  simp only [ctorsIn, Bool.and_eq_true] at h
  exact ctorIn_sound (List.all_eq_true.1 h.2 _ (mem_of_lookup hc))

/-- The fields of the constructors of the signature have no functions (`Inox.Encoded.Sig.fo`). -/
def foCtors (S : CSig) : Bool :=
  S.ctors.all (fun (_, _, fs) => foKinds (fun _ => true) (fs.map Prod.snd)) &&
    S.pctors.all fun (_, _, fs) => foKinds (fun _ => true) (fs.map Prod.snd)

theorem fo_of {S : CSig} (h : foCtors S = true) : S.sig.fo (fun _ => true) := by
  simp only [foCtors, Bool.and_eq_true] at h
  exact ⟨fun c s fs hc _ => List.all_eq_true.1 h.1 _ (mem_of_lookup hc),
    fun c s fs hc _ => List.all_eq_true.1 h.2 _ (mem_of_lookup hc)⟩

/-- The sorts without bags in them: those of no constructor of the signature, and those that
`nbSorts` keeps. -/
def nbOf (S : CSig) (s : Id) : Bool :=
  !S.allCtors.any (fun e => e.2.1 == s) || (nbSorts S).contains s

/-- The constructors of the sorts of `nbOf` have no bags in their fields (`Inox.Encoded.Sig.nb`). -/
def nbCheck (S : CSig) : Bool :=
  S.allCtors.all fun (_, s, fs) => !nbOf S s || nbKinds S.sig.flatElem (nbOf S) (fs.map Prod.snd)

theorem nb_of {S : CSig} (h : nbCheck S = true) : S.sig.nb (nbOf S) := by
  have key : ∀ c s fs, (c, s, fs) ∈ S.allCtors → nbOf S s = true →
      nbKinds S.sig.flatElem (nbOf S) (fs.map Prod.snd) = true := by
    intro c s fs hmem hs
    have h := List.all_eq_true.1 h _ hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rw [hs] at h
    simpa using h
  exact ⟨fun c s fs hc => key c s fs (List.mem_append_left _ (mem_of_lookup hc)),
    fun c s fs hc => key c s fs (List.mem_append_right _ (mem_of_lookup hc))⟩

/-- The program of `R` defines each sort of the signature as it gives it: with its type parameters,
its invariant and without an equality, with its constructors and no others
(`Inox.Typing.SortsIn`). -/
def sortsIn (S : CSig) (R : InputRead) : Bool :=
  S.sorts.all fun (s, tps, cs) =>
    (match lookup_sort R.sorts s with
      | .Ok (.Sort s' tps' inv none) =>
        decide (s' = s) && decide (tps' = tps) && decide (inv = S.invs.lookup s)
      | _ => false) &&
    cs.all (fun (c, ps) => match lookup_ctor R.ctors c with
      | .Ok (.Constructor c' s' ps') => decide (c' = c) && decide (s' = s) && paramsEq ps' ps
      | _ => false) &&
    R.ctors.all fun
      | .Constructor c s' ps => !decide (s' = s) || cs.any fun (c', ps') => decide (c' = c) && paramsEq ps ps'

theorem sorts_of {S : CSig} {R : InputRead} (h : sortsIn S R = true) :
    Inox.Typing.SortsIn S.sig.sorts S.sig.invs R.program := by
  intro s tps cs hs
  have h := List.all_eq_true.1 h _ (mem_of_lookup hs)
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, fun c ps hm => ?_, fun c c' ps hc => ?_⟩
  · split at h1
    · next s' tps' inv hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      exact hl
    · cases h1
  · have h2 := List.all_eq_true.1 h2 _ hm
    dsimp only at h2
    split at h2
    · next c' s' ps' hl =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨rfl, rfl⟩, hp⟩ := h2
      rw [hl, paramsEq_eq hp]
    · cases h2
  · obtain ⟨hm, s0, fs, he⟩ := Inox.Simplified.lookup_ctor_mem hc
    cases he
    have h3 := List.all_eq_true.1 h3 _ hm
    simp only [decide_true, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h3
    obtain ⟨⟨c'', ps'⟩, hm', rfl, hp⟩ := h3
    rw [paramsEq_eq hp]
    exact hm'

/-! ## Types of elements in the bodies of functions -/

mutual
/-- `T` resolves to `U` where its type parameters resolve as `ps` gives, and the types without type
parameters resolve to themselves (`resolvesTo_sound`). -/
def resolvesTo (ps : List (Id × Ty)) : Ty → Ty → Bool
  | .TypeParameter a, U => match ps.lookup a with
    | some V => tyEq V U
    | none => false
  | .TupleType ts, U => match U with
    | .TupleType us => resolvesAll ps ts us
    | _ => false
  | .SetType t, U => match U with
    | .SetType u => resolvesTo ps t u
    | _ => false
  | .BagType t, U => match U with
    | .BagType u => resolvesTo ps t u
    | _ => false
  | .MapType t t', U => match U with
    | .MapType u u' => resolvesTo ps t u && resolvesTo ps t' u'
    | _ => false
  | .FunctionType ts t, U => match U with
    | .FunctionType us u => resolvesAll ps ts us && resolvesTo ps t u
    | _ => false
  | .ADTType s ts, U => match U with
    | .ADTType s' us => decide (s = s') && resolvesAll ps ts us
    | _ => false
  | .IntegerType, U => tyEq .IntegerType U
  | .BooleanType, U => tyEq .BooleanType U
  | .UnitType, U => tyEq .UnitType U
  | .CharType, U => tyEq .CharType U
  | .RealType, U => tyEq .RealType U
  | .StringType, U => tyEq .StringType U
  | .BVType s n, U => tyEq (.BVType s n) U
  | .FPType e s, U => tyEq (.FPType e s) U
  | .RoundingModeType, U => tyEq .RoundingModeType U
  | .RefinementType _ _ _, _ | .PropType, _ | .PiType _ _, _ | .SigmaType _ _, _ => false
/-- `resolvesTo` of each type. -/
def resolvesAll (ps : List (Id × Ty)) : List Ty → List Ty → Bool
  | [], [] => true
  | t :: ts, u :: us => resolvesTo ps t u && resolvesAll ps ts us
  | _, _ => false
end

section
variable {O : Oracle} {ps : List (Id × Ty)} {env : List TypeBinding}

mutual
/-- A type of `resolvesTo` resolves to the type it is checked against, where the type parameters
that `ps` binds resolve to their types there. -/
theorem resolvesTo_sound (hO : O.Sound)
    (hps : ∀ a V, ps.lookup a = some V → O.resolve env (.TypeParameter a) = V) :
    ∀ (T U : Ty), resolvesTo ps T U = true → O.resolve env T = U
  | .TypeParameter a, U, h => by
    simp only [resolvesTo] at h
    split at h
    · next V hl => rw [hps a V hl, tyEq_eq h]
    · cases h
  | .TupleType ts, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesAll_sound hO hps ts _ h]
  | .SetType t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesTo_sound hO hps t _ h]
  | .BagType t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesTo_sound hO hps t _ h]
  | .MapType t t', U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesTo_sound hO hps t _ h.1, resolvesTo_sound hO hps t' _ h.2]
  | .FunctionType ts t, U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, Bool.false_eq_true] at h
    rw [hO.resolve]; simp only [resolvesAll_sound hO hps ts _ h.1, resolvesTo_sound hO hps t _ h.2]
  | .ADTType s ts, U, h => by
    cases U <;> simp only [resolvesTo, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    rw [hO.resolve]; simp only [resolvesAll_sound hO hps ts _ h]
  | .IntegerType, U, h | .BooleanType, U, h | .UnitType, U, h | .CharType, U, h
  | .RealType, U, h | .StringType, U, h | .BVType _ _, U, h | .FPType _ _, U, h
  | .RoundingModeType, U, h => by
    simp only [resolvesTo] at h
    rw [← tyEq_eq h, hO.resolve]
  | .RefinementType _ _ _, _, h | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h => by
    simp [resolvesTo] at h
/-- Types of `resolvesAll` resolve to the types they are checked against. -/
theorem resolvesAll_sound (hO : O.Sound)
    (hps : ∀ a V, ps.lookup a = some V → O.resolve env (.TypeParameter a) = V) :
    ∀ (ts us : List Ty), resolvesAll ps ts us = true →
    O.resolve_all env ts = us
  | [], [], _ => by rw [hO.resolve_all]
  | t :: ts, u :: us, h => by
    simp only [resolvesAll, Bool.and_eq_true] at h
    rw [hO.resolve_all]; simp only [resolvesTo_sound hO hps t u h.1, resolvesAll_sound hO hps ts us h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [resolvesAll] at h
end

end

/-- The type parameters `tparams`, bound to types that resolve to `vals`, resolve to these. -/
theorem bind_resolves {O : Oracle} (hO : O.Sound) {tys : List TypeBinding} :
    ∀ (tparams : List Id) (tps vals : List Ty), O.resolve_all tys tps = vals →
      ∀ a V, (tparams.zip vals).lookup a = some V →
        O.resolve (bind_types tparams tps tys) (.TypeParameter a) = V
  | [], _, _, _, a, V, h => by simp at h
  | _ :: _, [], vals, hr, a, V, h => by
    rw [hO.resolve_all] at hr
    subst hr
    simp at h
  | x :: xs, t :: ts, vals, hr, a, V, h => by
    rw [hO.resolve_all] at hr
    subst hr
    rw [hO.resolve]
    by_cases hax : a = x
    · subst hax
      simp only [List.zip_cons_cons, List.lookup, beq_self_eq_true, Option.some.injEq] at h
      simp only [bind_types, lookup_type, dite_true, h]
    · have hb : (a == x) = false := by simp [hax]
      simp only [List.zip_cons_cons, List.lookup, hb] at h
      have := bind_resolves hO xs ts _ rfl a V h
      rw [hO.resolve] at this
      simp only [bind_types, lookup_type, hax, dite_false]
      exact this

/-! ## Functions -/

/-- The program of `R` defines the function `f` with the type parameters `tparams`, the
parameters `params` and the body `body` (`Inox.Encoded.FunIn`). -/
def funIn (R : InputRead) (f : Id) (tparams params : List Id) (body : Expr) : Bool :=
  match lookup_fun R.funs f with
  | .Ok (.FunDef f' tps ps _ _ b) =>
    decide (f' = f) && decide (tps = tparams) && decide (ps = params) && exprEq b body
  | _ => false

theorem funIn_sound {R : InputRead} {f : Id} {tparams params : List Id} {body : Expr}
    (h : funIn R f tparams params body = true) : FunIn f tparams params body R.program := by
  unfold funIn at h
  split at h
  · next f' tps ps pts r b hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hb⟩ := h
    rw [exprEq_eq hb] at hl
    exact ⟨pts, r, hl⟩
  · cases h

/-- The types are known to differ: their computable equality finds them different, or one of
their lists is longer. -/
def tysDiff : List Ty → List Ty → Bool
  | [], [] => false
  | a :: as, b :: bs => tyFullEqFuel (tyDepth a + 1) a b == some false || tysDiff as bs
  | _, _ => true

theorem tysDiff_ne : ∀ {as bs : List Ty}, tysDiff as bs = true → as ≠ bs
  | [], [], h => by simp [tysDiff] at h
  | a :: as, b :: bs, h => by
    simp only [tysDiff, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · have := ((fullEqFuel_spec (tyDepth a + 1)).1 a b false h)
      intro he
      cases he
      simp at this
    · exact fun he => tysDiff_ne h (List.cons.inj he).2
  | [], _ :: _, _ | _ :: _, [], _ => by simp

/-- The interpretation of `f` at the type arguments `tps` that `lookup_interpretation` finds, as a
computable function: the first interpretation of `f` whose type arguments are not known to differ
from `tps` must have them. -/
def interpFind (f : Id) (tps : List Ty) : List Interpretation → Option (List Id × Expr)
  | [] => none
  | .Interpretation g us ps b :: rest =>
    if f = g then
      if tysEq tps us then some (ps, b) else if tysDiff tps us then interpFind f tps rest else none
    else interpFind f tps rest

theorem interpFind_sound {f : Id} {tps : List Ty} {params : List Id} {body : Expr} :
    ∀ {is : List Interpretation}, interpFind f tps is = some (params, body) →
      lookup_interpretation is f tps = .Ok (.Interpretation f tps params body)
  | [], h => by simp [interpFind] at h
  | .Interpretation g us ps b :: rest, h => by
    rw [lookup_interpretation]
    simp only [interpFind] at h
    by_cases hf : f = g
    · subst hf
      simp only [ite_true] at h
      split at h
      · next he =>
        cases tysEq_eq he
        cases h
        simp
      · split at h
        · next hd =>
          rw [dite_eq_right_of_eq_false (eq_false (fun hc => tysDiff_ne hd hc.2))]
          exact interpFind_sound h
        · cases h
    · simp only [hf, ite_false] at h
      rw [dite_eq_right_of_eq_false (eq_false (fun hc => hf hc.1))]
      exact interpFind_sound h

/-- The program of `R` interprets the uninterpreted function `f` at the type arguments `tps`, with the
parameters and the body that this gives (`Inox.Encoded.InterpIn`). -/
def interpOf (R : InputRead) (f : Id) (tps : List Ty) : Option (List Id × Expr) :=
  interpFind f tps R.interps

theorem interpOf_sound {R : InputRead} {f : Id} {tps : List Ty} {params : List Id} {body : Expr}
    (h : interpOf R f tps = some (params, body)) : InterpIn f tps params body R.program :=
  interpFind_sound h

/-- Both programs define the functions and the uninterpreted functions of the coverage `C` as
`Coverage.FunsIn` assumes, where the elements of bags are of the types `T0`: the input `R0` with
their bodies in the input, the encoded input `Re` with their encoded bodies, and the types of the
elements in the bodies of the functions resolve to those of the elements they are of. -/
def funsCheck (C : Coverage) (T0 : Nat → Ty) (R0 Re : InputRead) : Bool :=
  (C.sig.funs.all fun (f, is, _, _) =>
    match C.defs.lookup f, entryAt C.scopes f is with
    | some (tparams, params, body, body'), some c =>
      funIn R0 f tparams params body && funIn Re f tparams params body' &&
        c.types.all fun (i, T) => resolvesTo (tparams.zip (is.map T0)) T (T0 i)
    | _, _ => false) &&
  (C.sig.unint.all fun (f, is, ks, k) =>
    match interpOf R0 f (is.map T0), interpOf Re f (is.map fun i => encTy C.names (T0 i)) with
    | some (params, body), some (params', body') =>
      decide (params' = params) &&
        encodesCheck C.names C.sig C.elems (kindOf C.kinds C.sig ⟨C.elems, []⟩)
          (C.sig.total.contains (f, is)) (params.zip ks) body body' k (C.sig.flat.contains (f, is))
    | _, _ => false) &&
  C.sig.funsAt.all fun (f, tps, _, _) =>
    match C.defs.lookup f, entryOf C.scopesAt f tps with
    | some (tparams, params, body, body'), some c =>
      funIn R0 f tparams params body && funIn Re f tparams params body' &&
        Inox.Local.tysGround tps && c.types.all fun (i, T) => resolvesTo (tparams.zip tps) T (T0 i)
    | _, _ => false

/-- Where `funsCheck` holds, the programs of both inputs are what `Coverage.encoded` assumes of their
functions, given that the types of the elements of `C` are those of `T0`, without type parameters
to resolve. -/
theorem funsIn_of {O : Oracle} (hO : O.Sound) {C : Coverage} {T0 : Nat → Ty} {R0 Re : InputRead}
    (hel : ∀ i T, (i, T) ∈ C.elems → O.resolve [] T = T0 i)
    (h : funsCheck C T0 R0 Re = true) : C.FunsIn O R0.program Re.program T0 := by
  simp only [funsCheck, Bool.and_eq_true] at h
  obtain ⟨⟨hf, hu⟩, ha⟩ := h
  refine ⟨fun f is ks k tparams params body body' c hl hd hc => ?_,
    fun f is ks k hl => ?_, fun f tps ks k tparams params body body' c hl hd hc => ?_⟩
  · have h := List.all_eq_true.1 hf _ (entryAt_mem hl)
    simp only [hd, hc, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨funIn_sound h1, funIn_sound h2, fun tys tps hr i T hm => ?_⟩
    exact resolvesTo_sound hO (bind_resolves hO tparams tps _ hr) T (T0 i) (h3 _ hm)
  · have h := List.all_eq_true.1 hu _ (entryAt_mem hl)
    dsimp only at h
    rcases h0 : interpOf R0 f (is.map T0) with _ | ⟨params, body⟩
    · simp [h0] at h
    rcases he : interpOf Re f (is.map fun i => encTy C.names (T0 i)) with _ | ⟨params', body'⟩
    · simp [h0, he] at h
    simp only [h0, he, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨TeOf C.elems, _, _, _, interpOf_sound h0, interpOf_sound he,
      encodesCheck_sound h, fun i T hm => hel i T hm⟩
  · have h := List.all_eq_true.1 ha _ (entryOf_mem hl)
    simp only [hd, hc, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, hg⟩, h3⟩ := h
    refine ⟨funIn_sound h1, funIn_sound h2, fun tys i T hm => ?_⟩
    exact resolvesTo_sound hO
      (bind_resolves hO tparams tps _ (Inox.Local.resolve_all_ground hO tys hg)) T (T0 i) (h3 _ hm)

/-- Both programs define the signature of the coverage `C` as the encoding theorem assumes: the
constructors and the sorts (`ctorsIn`, `sortsIn`), of fields without functions (`foCtors`), and
without bags where `nbOf` says so (`nbCheck`), the
functions and the uninterpreted functions (`funsCheck`), and the signature has no merges of maps,
whose encoder needs an interpretation at every type. -/
def programsCheck (C : Coverage) (T0 : Nat → Ty) (R0 Re : InputRead) : Bool :=
  C.sig.merge.isNone && foCtors C.sig && nbCheck C.sig && ctorsIn C.sig R0 && ctorsIn C.sig Re &&
    sortsIn C.sig R0 && sortsIn C.sig Re && funsCheck C T0 R0 Re

end Inox.BagInput
