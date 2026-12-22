/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.QuotientCheck
import Inox.Quotient.Table

/-!
# The signature of a program with quotients

`withQuots` adds to a signature the functions that construct and read the quotients of the input
(`Quots`): the class function that each constructor of a quotient is lowered to at type arguments,
and the field that each function that reads a representation is lowered to at an instance. It keeps
only those that it finds to be of quotients of the input whose equality is kept, so nothing is
trusted of them. The graph `quotGraph` answers the class functions, and the others as another graph
does. `quotSig_of` proves what the lowering needs of the reading of quotients (`QuotSig`) of these.
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Quotient (readFn readB readChosen classGraph readGraph resultGraph)

/-- The functions that the quotients of the input are lowered to. -/
structure Quots where
  /-- each constructor of a quotient at type arguments, with its class function -/
  abs : List (Id × List Ty × Id) := []
  /-- each function that reads the representation of the values of an instance, with the field that
  it is lowered to -/
  reads : List (Id × Id × Id) := []

/-- The class function of the constructor `c` at `tps`, which no other entry has. -/
def Quots.absAt (Q : Quots) (c : Id) (tps : List Ty) : Option Id :=
  match Q.abs.find? fun e => e.1 == c && tysEqB e.2.1 tps with
  | some (_, _, g) => match Q.abs.find? (·.2.2 == g) with
    | some (c', tps', _) => if c' == c && tysEqB tps' tps then some g else none
    | none => none
  | none => none

theorem Quots.absAt_find {Q : Quots} {c g : Id} {tps : List Ty} (h : Q.absAt c tps = some g) :
    Q.abs.find? (·.2.2 == g) = some (c, tps, g) := by
  unfold absAt at h
  split at h
  · next g0 _ =>
    split at h
    · next c' tps' g' hf =>
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, ht⟩ := hc
        have hg : g' = g := by simpa using List.find?_some hf
        rw [hf, tysEqB_eq ht, hg]
      · cases h
    · cases h
  · cases h

/-- The constructors of the instance `s` in `tab` are of quotients of one field, `sel`, of the kind
`k`, and are lowered to constructors of the field `f'` of `P`. -/
def readEntryB (Ps P : Program) (K : Id → List Ty → Option Id) (sel f' s : Id) (k : LK) :
    Id × List Ty × Id × List LK → Bool
  | (c, tps, s', ks) => s' != s || (match ks with | [k'] => LK.eqB k' k | _ => false) && (sort_equality Ps c).isSome &&
      ctorFieldB Ps c sel && match K c tps with
        | some c' => ctorFieldB P c' f'
        | none => true
where
  /-- The constructor `c` of `P` has the one field `f`. -/
  ctorFieldB : Program → Id → Id → Bool
    | .Program _ cs _ _ _ _, c, f => match lookup_ctor cs c with
      | .Ok (.Constructor c0 _ ps) => c0 == c && fieldNames ps == [f]
      | _ => false

theorem ctorFieldB_spec {P : Program} {c f : Id} (h : readEntryB.ctorFieldB P c f = true) :
    ∃ ps, CtorIn c ps P ∧ fieldNames ps = [f] := by
  cases P with
  | Program fs cs ss is eqm ft =>
  simp only [readEntryB.ctorFieldB] at h
  split at h
  · next c0 s ps hc =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨ps, ⟨s, hc⟩, h⟩
  · cases h

/-- The signature `S` with the functions `Q` of the quotients of the input, where the constructors
at type arguments that have a kind are those of `tab`. -/
def withQuots (Ps P : Program) (S : LSig) (Q : Quots) (tab : List (Id × List Ty × Id × List LK)) :
    LSig :=
  { S with
    quots := fun c => (sort_equality Ps c).isSome
    quotf := fun f => Inox.Quotient.isRepB Ps f
    absf := fun c tps => match S.kinds c tps with
      | some (s, [k]) => if (sort_equality Ps c).isSome && S.eqSorts s then
          (Q.absAt c tps).map fun g => (g, s, k) else none
      | _ => none
    reads := fun f s => match readB Ps f, Q.reads.find? (fun e => e.1 == f && e.2.1 == s),
        tab.find? (·.2.2.1 == s) with
      | some sel, some (_, _, f'), some (_, _, _, [k]) =>
        if S.eqSorts s && tab.all (readEntryB Ps P S.ctors sel f' s k) then some (f', k) else none
      | _, _, _ => none }

/-- The graph that answers the class functions of `Q`, and the others as `G`. -/
noncomputable def quotGraph (S : LSig) (C : Codes) (Cd : Vals) (CT : DCodes) (Q : Quots)
    (G : Graph) : Graph := fun g =>
  match Q.abs.find? (·.2.2 == g) with
  | some (c, tps, _) => match S.kinds c tps with
    | some (s, [k]) => some (absBy S.kinds Cd S.ctors C CT c tps s k)
    | _ => G g
  | none => G g

theorem quotGraph_none {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes} {Q : Quots} {G : Graph}
    {g : Id} (h : ∀ e ∈ Q.abs, e.2.2 ≠ g) : quotGraph S C Cd CT Q G g = G g := by
  unfold quotGraph
  rw [List.find?_eq_none.mpr fun e he => by simpa using h e he]

/-- The signature and the graph of the quotients of the input are what the lowering needs of them,
for a graph `Gs` that reads the members `ch` and answers no function that is inlined, no invariant,
and those that are lowered to functions as these are. -/
theorem quotSig_of {Gs G : Graph} {Ps P : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
    {ch : Value → Value} {Q : Quots} {tab : List (Id × List Ty × Id × List LK)}
    (hT : InTab S.kinds tab)
    (hr : ∀ f sel, readFn Ps f = some sel → Gs f = some (readChosen Ps ch sel))
    (inl : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none)
    (inv : ∀ c x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq,
      Ps = .Program fns cs ss is eqm ft → lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
        lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → Gs i = none)
    (ans : ∀ f o g ks k hs, S.funs f o = some (g, ks, k) → Gs f = some hs →
      ∃ gg, quotGraph S C Cd CT Q G g = some gg ∧ ∀ vs vs',
        Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
          (∀ v, hs vs = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.ctors C k v v' CT ∧ gg vs' = .Ok v') ∧
          (hs vs = .Stuck → gg vs' = .Stuck))
    (ctors : ∀ c tps s ks, S.kinds c tps = some (s, ks) → S.eqSorts s = true →
      ∃ c', S.ctors c tps = some c')
    (repD : CT.plain = false → CT.rep = C.rep) :
    QuotSig Gs (quotGraph S C Cd CT Q G) Ps P (withQuots Ps P S Q tab) C Cd CT ch where
  inl := inl
  inv := inv
  ans := ans
  quots c h := by
    simpa only [withQuots, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] using h
  ctors := ctors
  abs c tps g s k h := by
    simp only [withQuots] at h ⊢
    split at h
    · next s0 k0 hk =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true] at hc
        obtain ⟨g0, hg, he⟩ := Option.map_eq_some_iff.mp h
        cases he
        refine ⟨Option.isSome_iff_exists.mp hc.1, hc.2, hk, ?_⟩
        simp only [quotGraph, Quots.absAt_find hg, hk]
      · cases h
    · cases h
  read f s f' k h := by
    simp only [withQuots] at h ⊢
    split at h
    · next sel _ _ _ _ _ _ _ hsel _ _ =>
      split at h
      · next hc =>
        cases h
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        refine ⟨sel, hr f sel (by rw [← Inox.Quotient.readB_eq]; exact hsel), hc.1, fun c tps ks hck => ?_⟩
        have := hc.2 _ (hT _ _ _ _ hck)
        simp only [readEntryB, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at this
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := this
        obtain ⟨ps, hp, hn⟩ := ctorFieldB_spec h3
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h2
        refine ⟨?_, ⟨e, ps, he, hp, hn⟩, fun c' hc' => ?_⟩
        · split at h1
          · rw [LK.eqB_eq _ _ h1]
          · cases h1
        rw [hc'] at h4
        exact ctorFieldB_spec h4
      · cases h
    · cases h
  repD := repD

/-- The constructors of quotients have one field. -/
def quotFieldB : Program → Bool
  | P@(.Program _ cs _ _ _ _) => (ctorNames P).all fun c => (sort_equality P c).isNone ||
    match lookup_ctor cs c with
    | .Ok (.Constructor _ _ [_]) => true
    | _ => false

/-- The constructors and the fields of the signature with quotients are lowered as those of the
signature. -/
theorem ctors_withQuots {Ps P : Program} {S : LSig} {Q : Quots}
    {tab : List (Id × List Ty × Id × List LK)} (hC : Ctors Ps P S) (h : quotFieldB Ps = true) :
    Ctors Ps P (withQuots Ps P S Q tab) :=
  { hC with
    quotF := fun c fs hc hq f hf => by
      cases Ps with
      | Program fs' cs ss is eqm ft =>
      obtain ⟨s, hc⟩ := hc
      have hq : (sort_equality (.Program fs' cs ss is eqm ft) c).isSome = true := hq
      obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hq
      simp only [quotFieldB, List.all_eq_true] at h
      have := h c (ctorNames_of_eq he)
      simp only [he, Option.isNone_some, Bool.false_or, hc] at this
      split at this
      · next p hk =>
        cases hk
        obtain ⟨sel, T⟩ := p
        obtain rfl : f = sel := by simpa [fieldNames] using hf
        exact Inox.Quotient.isRepB_iff.mpr ⟨c, c, s, T, hq, hc⟩
      · cases this }

end Inox.Lowered
