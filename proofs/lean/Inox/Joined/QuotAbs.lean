/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.OfTyAll
import Inox.Joined.ParamTyping
import Inox.Lowered.QuotientCheck

/-!
# The class functions of the query answer with values of their types

A class function gives the lowering of the quotient of a representation at the construction of its
datatype from the lowering of the representation (`absBy`). What a value of a kind whose equality is kept is lowered to is of the
datatype that the kind has in the query (`hasV_of_low`), where the constructors of the datatypes are
those of the kinds (`KindData`). So the class functions answer with values of their types, and with
the same one for the arguments that are the same SMT value (`graphTy_abs`).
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

/-- The kind is no tuple, or the query has the type of these. -/
def TupOk (D : List Data) (nm : Id → Id) (k : LK) : Prop :=
  ∀ ks, k = .tuple ks → FragTy D (kindLowTy nm k)

/-- What a value of a kind of `E` is lowered to, without type arguments, is of the type of the kind
in the query. -/
theorem hasV_of_low_aux (hB : BaseOk K.kinds E T) (hD : KindData D K E nm) (hDO : DataOk D) {k : LK} {v : Value} (h : Has K.kinds Cd k v) :
    (repKind E k = true → TupOk D nm k → ∀ w, Own.VK K C k v w CT → noTps w = true → HasV D w (kindLowTy nm k)) ∧
      ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (repKind E) = true →
        FragTys D (ks.map (kindLowTy nm)) → ∀ ws, Own.VKs K C ks vs ws CT →
          noTpss ws = true → HasVs D ws (ks.map (kindLowTy nm)) := by
  induction h with
  | int | bool =>
    refine ⟨fun _ _ w hw _ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨-, rfl⟩ := hw
    trivial
  | real h =>
    refine ⟨fun _ _ w hw _ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨-, rfl⟩ := hw
    exact rat_of_canon h.1 h.2
  | str h =>
    refine ⟨fun _ _ w hw _ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨-, rfl⟩ := hw
    exact h
  | bv h =>
    refine ⟨fun _ _ w hw _ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨-, rfl⟩ := hw
    exact ⟨rfl, rfl, h⟩
  | tupleNil =>
    refine ⟨fun _ hT w hw _ => ?_, fun ks vs h1 h2 _ _ ws hw _ => ?_⟩
    · obtain ⟨ws, rfl, hw⟩ := Own.vk_tuple_inv hw
      cases ws with
      | nil => exact ⟨hT _ rfl, trivial⟩
      | cons => exact hw.elim
    cases h1; cases h2
    cases ws with
    | nil => trivial
    | cons => exact hw.elim
  | tupleCons _ _ ih ihr =>
    refine (fun h => ⟨fun hk hT w hw hn => ?_, h⟩) fun ks vs h1 h2 hk hF ws hw hn => ?_
    · cases h1; cases h2
      simp only [List.all_cons, Bool.and_eq_true] at hk
      cases ws with
      | nil => exact hw.elim
      | cons w ws =>
        simp only [noTpss, Bool.and_eq_true] at hn
        exact ⟨ih.1 hk.1 (fun _ _ => hF.1) _ hw.1 hn.1, ihr.2 _ _ rfl rfl hk.2 hF.2 _ hw.2 hn.2⟩
    · obtain ⟨ws, rfl, hw⟩ := Own.vk_tuple_inv hw
      have hT := hT _ rfl
      have hF := (fragTy_tuple hT).1
      rw [kindLowTy, kindLowTys_map] at hT ⊢
      rw [kindLowTys_map] at hF
      exact ⟨hT, h _ _ rfl rfl (repKind_tuple.symm.trans hk) (fragTys_iff.mpr hF) _ hw hn⟩
  | @data s c tps ks vs hc h hd ih =>
    refine ⟨fun hk _ w hw hn => ?_, fun _ _ h => by cases h⟩
    obtain ⟨c', tps', θ, ks', vs', rfl, hK, hk', hs⟩ := Own.vk_adt_iff.mp hw
    simp only [noTps, Bool.and_eq_true, List.isEmpty_iff] at hn
    obtain ⟨rfl, hn⟩ := hn
    obtain ⟨he, d, i, fs, hf, hnm, hfs⟩ := hD _ _ _ _ _ hk' hk hK
    obtain rfl : θ = tps := (hB _ _ _ _ hk' hk).2.symm.trans (hB _ _ _ _ hc hk).2
    rw [hc] at hk'
    cases hk'
    have hF : FragTys D (ks.map (kindLowTy nm)) := by
      rw [← hfs, fragTys_iff]
      intro T hT
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hT
      obtain ⟨hdm, hcm⟩ := findCtor_spec hf
      exact hDO.fields d hdm _ (List.mem_of_getElem? hcm) f hf'
    have := ih.2 _ _ rfl rfl he hF _ hs hn
    rw [← hfs] at this
    exact ⟨rfl, d, i, fs, hf, hnm, this⟩
  | _ => exact ⟨fun h => by simp [repKind] at h, fun _ _ h => by cases h⟩

/-- `hasV_of_low_aux` of a value that is lowered with representatives. -/
theorem hasV_of_low {O : Oracle} {Ps P : Program} {E' : Id → Bool} (hB : BaseOk K.kinds E T)
    (hD : KindData D K E nm) (hDO : DataOk D) (hR : RepsOk O Ps P K.kinds Cd E' C.rep) {k : LK}
    {v w : Value} (h : Has K.kinds Cd k v) (hk : repKind E k = true) (hT : TupOk D nm k) (hw : VK K C k v w CT) (hn : noTps w = true) :
    HasV D w (kindLowTy nm k) := by
  obtain ⟨u, hu, hw⟩ := vk_rep.mp hw
  exact (hasV_of_low_aux (Cd := ⟨Cd.code, fun _ => True⟩) hB hD hDO (has_repV hR hu h)).1 hk hT w hw hn

/-- The class function of a quotient answers the values of the datatype of the quotient, one of `S`,
whose values are of integers, Booleans, strings, bit vectors, reals and datatypes of `S`, with values
of the datatype. -/
theorem graphTy_abs {O : Oracle} {Ps P : Program} {E' : Id → Bool} {G : Graph} {S : List Id}
    (hB : BaseOk K.kinds E T) (hD : KindData D K E nm) (hR : RepsOk O Ps P K.kinds Cd E' C.rep)
    (hDO : DataOk D) (hS : S.all (plainData D S) = true) {c s : Id} {tps : List Ty} {k : LK}
    (hc : K.kinds c tps = some (s, [k])) (hs : E s = true) {g : Sig} {x : Id}
    (hG : G g.name = some (absBy K Cd C CT c tps s k)) (hret : g.ret = kindLowTy nm (.data s))
    (hps : g.params = [(x, kindLowTy nm (.data s))])
    (hp : plainQField S (kindLowTy nm (.data s)) = true) :
    GraphTy G D g := by
  refine ⟨_, hG, fun vs v hvs h => ?_⟩
  obtain ⟨hn, d, θ, y, y', rfl, -, hy, hd, -, hv⟩ := absBy_some h
  refine ⟨hret ▸ hasV_of_low hB hD hDO hR (k := .data s) (.data hc (.tupleCons hy .tupleNil) hd) hs nofun hv hn,
    fun vs' v' hvs' ht h' => ?_⟩
  obtain ⟨-, d', θ', z, z', rfl, -⟩ := absBy_some h'
  rw [hps] at hvs hvs'
  obtain ⟨rfl, rfl, rfl⟩ : d = d' ∧ θ = θ' ∧ y' = z' := by
    cases hvs with
    | cons h1 _ => cases hvs' with
      | cons h2 _ => simpa using trV_inj_plain hDO hS _ _ _ hp h1 h2 (by simpa using ht)
  rw [h] at h'
  cases h'
  rfl

end
end Inox.Joined
