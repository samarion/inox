/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ChosenCodes
public import Inox.Joined.HeldGraph
public import Inox.Joined.PiTypings
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# The graph and the codes that the input is read with

The proof of the link reads the input with a graph `Gs`, and lowers its values with codes `C`.
`InputOn` says what it needs of these: the invariants, the predicates of refinements and those that
the typings read are as in the semantics, and the values that the input constructs and reads are
those that the lowering relates (`Source`). A program without quotients is read with no graph
(`inputOn_none`), and one with quotients with the graph that reads the chosen members of the classes
(`inputOn_quotients`), under the assumption that Stainless proves of it. The features that aren't
supported next to quotients are checked to be used only without (`LSig.hasQuots`), where `plain` gives
back the graph and the codes that the proofs about them know.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasQuotients QuotientAssumption TypedRep CmpArgs SortsCmp cmpT fieldShapes readFn)

/-- What the proof of the link needs of the graph `Gs` that the input is read with, and of the codes
`C` of its values. -/
structure InputOn [ByResults] (Gs G : Graph) (O : Oracle) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (cd : Ty → Value → Int) : Prop where
  invs : InvsOn Gs O Ps
  refs : RefsOn Gs O Ps (truthOk S) !S.hasQuots
  truth : TruthOn Gs O Ps (truthOk S)
  src : Source Gs G O Ps P S C Cd CT
  plain : S.hasQuots = false → Gs = noGraph ∧ C = codesT O Ps cd

section
variable {G : Graph} {O : Oracle} {fns : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes} {P : Program} {S : LSig}
  {cd : Ty → Value → Int}

local notation "Ps" => Program.Program fns cs ss is eqm ft

/-- A program without quotients is read as it is. -/
theorem inputOn_none [ByResults] {Cd : Vals} {CT : DCodes} (hO : O.Sound) (hR : O.Respects)
    (hT : O.TypingWF Ps) (hsrc : Source noGraph G O Ps P S (codesT O Ps cd) Cd CT) :
    InputOn noGraph G O Ps P S (codesT O Ps cd) Cd CT cd where
  invs := invsOn_noGraph (invsHeld hO (decides hO hR hT _))
  refs := refsOn_noGraph hO hT (refsHeld hO (decides hO hR hT _))
  truth := truthOn_noGraph
  src := hsrc
  plain _ := ⟨rfl, rfl⟩

/-- The graph of the chosen members answers none of the functions of `B`, where none of them reads a
representation or is of `A`. -/
theorem heldOn_srcGraph {E : Bool → Id → Bool} {A : Id → Option (List Ty)}
    (h : ∀ f, (heldSet fns).contains f = true → readFn Ps f = none ∧ A f = none) :
    HeldOn (srcGraph E O Ps A) fns := fun f hf => by
  obtain ⟨h1, h2⟩ := h f hf
  simp [srcGraph, Inox.Quotient.classGraph, Inox.Quotient.readGraph, Inox.Quotient.resultGraph, h1,
    h2]

/-- A program with quotients is read with the graph of the chosen members of their classes, under
the assumption that Stainless proves of it. -/
theorem inputOn_quotients [ByResults] {E : Bool → Id → Bool} {A : Id → Option (List Ty)}
    {vars : List (Id × Ty)} {qs : List Expr} {σ : Id → Id} {CT : DCodes}
    {code : Id → Value → Prop} {B : Id → Bool} {D : Id → List Ty} (hO : O.Sound) (hR : O.Respects)
    (hT : O.TypingWF Ps) (hh : heldOk fns ss = true) (hB : S.held = heldSet fns) (hq : S.hasQuots = true)
    (hr : ∀ f, (heldSet fns).contains f = true → readFn Ps f = none ∧ A f = none)
    (hE : HasQuotients Ps) (hC : Ctors Ps P S) (hQ : QuotKinds Ps S.kinds B D σ)
    (hK : KindTys Ps S.kinds B D σ)
    (hBE : ∀ s, B s = true → S.clSorts s = true)
    (hcl : ∀ {g : Id} {v : Value}, code g v → ∃ ps b env, v = .ClosureV ps b env) (hS : SortsCmp E Ps)
    (hcmp : ∀ s, B s = true → cmpT E false (.ADTType (σ s) (D s)) = true)
    (hA : QuotientAssumption (LinkRep E O Ps) O Ps (fieldShapes Ps) A vars qs)
    (hcon : ConstructsTyped (srcGraph E O Ps A) O Ps S.kinds B)
    (hsig : QuotSig (srcGraph E O Ps A) G Ps P S (linkCodes E O Ps cd)
      ⟨code, TypedData O Ps S.kinds B⟩ CT B (leastRep E O Ps))
    (hlem : ∀ f, S.lemmas f = none) (hhold : ∀ p, S.holdsP p = true → ∀ env, ∃ m,
      ftruth (srcGraph E O Ps A) O Ps m env p = .Ok true) :
    InputOn (srcGraph E O Ps A) G O Ps P S (linkCodes E O Ps cd)
      ⟨code, TypedData O Ps S.kinds B⟩ CT cd where
  invs := invsOn_of_heldOk hO (decides hO hR hT _) hh (heldOn_srcGraph hr)
  refs := {
    value := fun E p h fuel w hw => ⟨fuel, refsOn_value hO (decides hO hR hT _) hh (heldOn_srcGraph hr)
      (by simpa [truthOk, hq, hB] using h) hw⟩
    app := fun h => by rw [hq] at h; cases h }
  truth := fun h he => value_held hh (heldOn_srcGraph hr)
    (by simpa [truthOk, hq, hB] using h) he
  src := by
    rw [linkCodes_of_eq hE] at hsig ⊢
    exact source_of_typed hO hT hC hQ hK hBE hcl hS hcmp hA hcon hsig hlem hhold
  plain h := by rw [hq] at h; cases h

end

end Inox.Joined
