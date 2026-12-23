/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.OfTyAll
public import Inox.Joined.ParamTyping
public import Inox.Lowered.QuotientCheck
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# The class functions of the query answer with values of their types

A class function gives the lowering of the quotient of a representation at the construction of its
datatype from the lowering of the representation (`absBy`). The values of a kind whose equality is kept
have lowerings of the datatype that the kind has in the query (`lowersTo_typed`), where the constructors
of the datatypes are those of the kinds (`KindData`). The class functions answer with these.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

mutual
/-- The type in the query of the values of a kind whose equality is kept, where `nm` names the
datatypes of the kinds. -/
def kindLowTy (nm : Id → Id) : LK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .str => .StringType
  | .bv s w => .BVType s w
  | .data s => .ADTType (nm s) []
  | .tuple ks => .TupleType (kindLowTys nm ks)
  | .mset _ e => .SetType (kindLowTy nm e)
  | _ => .UnitType
/-- `kindLowTy` of each kind. -/
def kindLowTys (nm : Id → Id) : List LK → List Ty
  | [] => []
  | k :: ks => kindLowTy nm k :: kindLowTys nm ks
end

theorem kindLowTys_map {nm : Id → Id} : ∀ ks : List LK, kindLowTys nm ks = ks.map (kindLowTy nm)
  | [] => rfl
  | k :: ks => by rw [kindLowTys, kindLowTys_map ks]; rfl

/-- The constructors that those of the kinds of `E` are lowered to are of the datatypes that `nm`
names, of fields of the types of the kinds of the fields. -/
def KindData (D : List Data) (K : CMap) (E : Id → Bool) (nm : Id → Id) : Prop :=
  ∀ c θ s ks c', K.kinds c θ = some (s, ks) → E s = true → K c θ = some c' →
    ks.all (repKind E) = true ∧
      ∃ d i fs, findCtor D c' = some (d, i, fs) ∧ d.name = nm s ∧
        fs.map Prod.snd = ks.map (kindLowTy nm)

/-- `KindData` of the entries of a table of kinds. -/
def kindDataB (D : List Data) (K : Id → List Ty → Option Id) (E : Id → Bool) (nm : Id → Id)
    (tab : List (Id × List Ty × Id × List LK)) : Bool :=
  tab.all fun (c, θ, s, ks) => !E s || match K c θ with
    | some c' => ks.all (repKind E) && match findCtor D c' with
      | some (d, _, fs) => d.name == nm s && tysEqB (fs.map Prod.snd) (ks.map (kindLowTy nm))
      | none => false
    | none => true

theorem kindData_of {D : List Data} {K : CMap} {E : Id → Bool} {nm : Id → Id}
    {tab : List (Id × List Ty × Id × List LK)}
    (hT : Inox.Lowered.InTab K.kinds tab) (h : kindDataB D K E nm tab = true) :
    KindData D K E nm := by
  intro c θ s ks c' hk hs hc
  have := List.all_eq_true.mp h _ (hT _ _ _ _ hk)
  simp only [hs, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  refine ⟨this.1, ?_⟩
  have h2 := this.2
  split at h2
  · next d i fs hf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨d, i, fs, hf, h2.1, tysEqB_eq h2.2⟩
  · cases h2

section
variable [FunTyping] {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals}
  {E : Id → Bool} {nm : Id → Id} {T : Id → List Ty}

/-- The query has the type of the kind where this is one of tuples or of sets. -/
def PartsOk (D : List Data) (nm : Id → Id) (k : LK) : Prop :=
  match k with
  | .tuple _ | .mset _ _ => FragTy D (kindLowTy nm k)
  | _ => True

omit [FunTyping] in
theorem partsOk_of_frag {k : LK} (h : FragTy D (kindLowTy nm k)) : PartsOk D nm k := by
  cases k <;> trivial

/-- The value is of the type in the query of the values of the kind. -/
def LowTyped (D : List Data) (nm : Id → Id) (k : LK) (w : Value) : Prop := HasV D w (kindLowTy nm k)

/-- The values of the kinds of `E` have lowerings of the types of the kinds in the query, where their
values of quotients are their own representatives. -/
theorem lowersTo_typed (hD : KindData D K E nm) (hDO : DataOk D)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c') :
    LowersTo K Cd C CT E (LowTyped D nm) (PartsOk D nm) := by
  suffices H : ∀ {k : LK} {v : Value}, Has K.kinds ⟨Cd.code, fun _ => True⟩ k v →
      (PartsOk D nm k → repKind E k = true → ∃ w, HasV D w (kindLowTy nm k) ∧ Own.VK K C k v w CT) ∧
        ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (repKind E) = true →
          FragTys D (ks.map (kindLowTy nm)) → ∃ ws, HasVs D ws (ks.map (kindLowTy nm)) ∧
            Own.VKs K C ks vs ws CT from fun k v hG hk h => (H h).1 hG hk
  intro k v h
  induction h with
  | int n => exact ⟨fun _ _ => ⟨.IntV n, trivial, ⟨_, rfl⟩, rfl⟩, fun _ _ h => by cases h⟩
  | bool b => exact ⟨fun _ _ => ⟨.BoolV b, trivial, ⟨_, rfl⟩, rfl⟩, fun _ _ h => by cases h⟩
  | @real n d h =>
    exact ⟨fun _ _ => ⟨.RealV n d, rat_of_canon h.1 h.2, ⟨_, _, rfl, h⟩, rfl⟩, fun _ _ h => by cases h⟩
  | @str cs h => exact ⟨fun _ _ => ⟨.StringV cs, h, ⟨_, rfl, h⟩, rfl⟩, fun _ _ h => by cases h⟩
  | @bv s w x h =>
    exact ⟨fun _ _ => ⟨.BVV s w x, ⟨rfl, rfl, h⟩, ⟨_, rfl, h⟩, rfl⟩, fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun hT _ => ⟨.TupleV [], ⟨hT, trivial⟩, trivial⟩, fun ks vs h1 h2 _ _ => ?_⟩
    cases h1; cases h2
    exact ⟨[], trivial, trivial⟩
  | tupleCons _ _ ih ihr =>
    refine (fun h => ⟨fun hT hk => ?_, h⟩) ?_
    · intro ks vs h1 h2 hk hF
      cases h1; cases h2
      simp only [List.all_cons, Bool.and_eq_true] at hk
      obtain ⟨w, a1, a2⟩ := ih.1 (partsOk_of_frag hF.1) hk.1
      obtain ⟨ws, b1, b2⟩ := ihr.2 _ _ rfl rfl hk.2 hF.2
      exact ⟨w :: ws, ⟨a1, b1⟩, a2, b2⟩
    · have hT : FragTy D (kindLowTy nm (.tuple _)) := hT
      have hF := (fragTy_tuple hT).1
      rw [kindLowTys_map] at hF
      obtain ⟨ws, h1, h2⟩ := h _ _ rfl rfl (repKind_tuple.symm.trans hk) (fragTys_iff.mpr hF)
      exact ⟨.TupleV ws, by rw [kindLowTy, kindLowTys_map] at hT ⊢; exact ⟨hT, h1⟩, h2⟩
  | @mset e A A' xs _ _ _ ih =>
    refine ⟨fun hT hk => ?_, fun _ _ h => by cases h⟩
    have hT : FragTy D (.SetType (kindLowTy nm e)) := hT
    obtain ⟨ws, h⟩ := pm_ex (R := fun x w => HasV D w (kindLowTy nm e) ∧ Own.VK K C e x w CT)
      fun x hx => (ih x hx).1 (partsOk_of_frag hT.1) hk
    refine ⟨.SetV (kindLowTy nm e) ws, ⟨erase_frag hT.1, hT, hasVall_iff.mpr fun w hw => ?_⟩,
      pm_mono (fun _ _ h => h.2) h⟩
    obtain ⟨_, -, h, -⟩ := h.2 w hw
    exact h
  | @data s c tps ks vs hc h hd ih =>
    refine ⟨fun _ hk => ?_, fun _ _ h => by cases h⟩
    obtain ⟨c', hc'⟩ := hK _ _ _ _ hc hk
    obtain ⟨he, d, i, fs, hf, hnm, hfs⟩ := hD _ _ _ _ _ hc hk hc'
    have hF : FragTys D (ks.map (kindLowTy nm)) := by
      rw [← hfs, fragTys_iff]
      intro T hT
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hT
      obtain ⟨hdm, hcm⟩ := findCtor_spec hf
      exact hDO.fields d hdm _ (List.mem_of_getElem? hcm) f hf'
    obtain ⟨ws, h1, h2⟩ := ih.2 _ _ rfl rfl he hF
    rw [← hfs] at h1
    exact ⟨.ADTV c' [] ws, ⟨rfl, d, i, fs, hf, hnm, h1⟩, Own.vk_data.mpr (.mk hc' hc (Own.vks_rels.mp h2))⟩
  | _ => exact ⟨fun _ h => by simp [repKind] at h, fun _ _ h => by cases h⟩

end
end Inox.Joined
