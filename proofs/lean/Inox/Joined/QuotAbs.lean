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
datatypes of the kinds, and those of the wrappers of type parameters by their constructors. -/
def kindLowTy (nm : Id → Id) : LK → Ty
  | .int => .IntegerType
  | .bool => .BooleanType
  | .real => .RealType
  | .str => .StringType
  | .bv s w => .BVType s w
  | .char => .BVType false 16
  | .sbv w => .BVType false w
  | .wrap w => .ADTType (nm w.2) []
  | .data s => .ADTType (nm s) []
  | .code _ => .IntegerType
  | .tuple ks => .TupleType (kindLowTys nm ks)
  | .mset _ e => .SetType (kindLowTy nm e)
  | .mmap _ _ k w => .MapType (kindLowTy nm k) (kindLowTy nm w)
  | _ => .UnitType
/-- `kindLowTy` of each kind. -/
def kindLowTys (nm : Id → Id) : List LK → List Ty
  | [] => []
  | k :: ks => kindLowTy nm k :: kindLowTys nm ks
end

theorem kindLowTys_map {nm : Id → Id} : ∀ ks : List LK, kindLowTys nm ks = ks.map (kindLowTy nm)
  | [] => rfl
  | k :: ks => by rw [kindLowTys, kindLowTys_map ks]; rfl

mutual
/-- The constructors of the wrappers of type parameters in a kind, outside of the fields of datatypes. -/
def wrapsIn : LK → List Id
  | .wrap w => [w.2]
  | .tuple ks => wrapsIns ks
  | .mset _ e => wrapsIn e
  | .mmap _ _ k w => wrapsIn k ++ wrapsIn w
  | _ => []
/-- `wrapsIn` of each kind. -/
def wrapsIns : List LK → List Id
  | [] => []
  | k :: ks => wrapsIn k ++ wrapsIns ks
end

theorem wrapsIns_eq : ∀ ks : List LK, wrapsIns ks = ks.flatMap wrapsIn
  | [] => rfl
  | k :: ks => by rw [wrapsIns, wrapsIns_eq ks]; rfl

/-- The type in the query of a kind of keys whose type counts as infinite does too. -/
theorem countless_kindLowTy {nm : Id → Id} {k : LK} (h : keyKindInf k = true) :
    countless (kindLowTy nm k) = true := by
  cases k <;> simp only [keyKindInf, Bool.false_eq_true] at h <;> rfl

/-- The constructor `c` of a wrapper is lowered to the only constructor of the datatype that `nm` names,
of one field of the integers. -/
def WrapD (D : List Data) (nm : Id → Id) (c : Id) : Prop :=
  (∃ d i f, findCtor D c = some (d, i, [(f, .IntegerType)]) ∧ d.name = nm c) ∧
    ∀ c' d i fs, findCtor D c' = some (d, i, fs) → d.name = nm c → c' = c

/-- `WrapD`, as a check. -/
def wrapDB (D : List Data) (nm : Id → Id) (c : Id) : Bool :=
  (match findCtor D c with
    | some (d, _, [(_, .IntegerType)]) => d.name == nm c
    | _ => false) && D.all fun d => d.name != nm c || d.ctors.all (·.1 == c)

theorem wrapD_of {D : List Data} {nm : Id → Id} {c : Id} (h : wrapDB D nm c = true) : WrapD D nm c := by
  simp only [wrapDB, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun c' d i fs hf hd => ?_⟩
  · split at h1
    · next d i f hf => exact ⟨d, i, f, hf, by simpa using h1⟩
    · cases h1
  · obtain ⟨hm, hc⟩ := findCtor_spec hf
    have := h2 d hm
    simp only [hd, bne_self_eq_false, Bool.false_or, List.all_eq_true, beq_iff_eq] at this
    exact this _ (List.mem_of_getElem? hc)

/-- The wrappers of the kind are lowered as `WrapD` says. -/
def WrapsOk (D : List Data) (nm : Id → Id) (k : LK) : Prop := ∀ c ∈ wrapsIn k, WrapD D nm c

/-- `WrapsOk`, as a check. -/
def wrapsOkB (D : List Data) (nm : Id → Id) (k : LK) : Bool := (wrapsIn k).all (wrapDB D nm)

theorem wrapsOk_of {D : List Data} {nm : Id → Id} {k : LK} (h : wrapsOkB D nm k = true) :
    WrapsOk D nm k := fun c hc => wrapD_of (List.all_eq_true.mp h c hc)

theorem wrapsOk_tuple {D : List Data} {nm : Id → Id} {ks : List LK} (h : WrapsOk D nm (.tuple ks)) :
    ∀ k ∈ ks, WrapsOk D nm k := fun k hk c hc =>
  h c (by rw [wrapsIn, wrapsIns_eq]; exact List.mem_flatMap.mpr ⟨k, hk, hc⟩)

theorem wrapsOk_cons {D : List Data} {nm : Id → Id} {k : LK} {ks : List LK}
    (h : WrapsOk D nm (.tuple (k :: ks))) : WrapsOk D nm k ∧ WrapsOk D nm (.tuple ks) :=
  ⟨fun c hc => h c (by simp [wrapsIn, wrapsIns, hc]),
    fun c hc => h c (by simp only [wrapsIn, wrapsIns] at hc ⊢; exact List.mem_append_right _ hc)⟩

theorem wrapsOk_set {D : List Data} {nm : Id → Id} {A : Option Ty} {e : LK}
    (h : WrapsOk D nm (.mset A e)) : WrapsOk D nm e := fun c hc => h c (by simpa [wrapsIn] using hc)

theorem wrapsOk_map {D : List Data} {nm : Id → Id} {A B : Option Ty} {k w : LK}
    (h : WrapsOk D nm (.mmap A B k w)) : WrapsOk D nm k ∧ WrapsOk D nm w :=
  ⟨fun c hc => h c (by simp [wrapsIn, hc]), fun c hc => h c (by simp [wrapsIn, hc])⟩

/-- The constructors that those of the kinds of `E` are lowered to are of the datatypes that `nm`
names, of fields of the types of the kinds of the fields. -/
def KindData (D : List Data) (K : CMap) (E : Id → Bool) (nm : Id → Id) : Prop :=
  ∀ c θ s ks c', K.kinds c θ = some (s, ks) → E s = true → K c θ = some c' →
    ks.all (repKind E) = true ∧
      (∃ d i fs, findCtor D c' = some (d, i, fs) ∧ d.name = nm s ∧
        fs.map Prod.snd = ks.map (kindLowTy nm)) ∧ ∀ k ∈ ks, WrapsOk D nm k

/-- `KindData` of the entries of a table of kinds. -/
def kindDataB (D : List Data) (K : Id → List Ty → Option Id) (E : Id → Bool) (nm : Id → Id)
    (tab : List (Id × List Ty × Id × List LK)) : Bool :=
  tab.all fun (c, θ, s, ks) => !E s || match K c θ with
    | some c' => ks.all (repKind E) && (match findCtor D c' with
      | some (d, _, fs) => d.name == nm s && tysEqB (fs.map Prod.snd) (ks.map (kindLowTy nm))
      | none => false) && ks.all (wrapsOkB D nm)
    | none => true

theorem kindData_of {D : List Data} {K : CMap} {E : Id → Bool} {nm : Id → Id}
    {tab : List (Id × List Ty × Id × List LK)}
    (hT : Inox.Lowered.InTab K.kinds tab) (h : kindDataB D K E nm tab = true) :
    KindData D K E nm := by
  intro c θ s ks c' hk hs hc
  have := List.all_eq_true.mp h _ (hT _ _ _ _ hk)
  simp only [hs, hc, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  refine ⟨this.1.1, ?_, fun k hk => wrapsOk_of (List.all_eq_true.mp this.2 k hk)⟩
  have h2 := this.1.2
  split at h2
  · next d i fs hf =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h2
    exact ⟨d, i, fs, hf, h2.1, tysEqB_eq h2.2⟩
  · cases h2

section
variable [FunTyping] {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals}
  {E : Id → Bool} {nm : Id → Id} {T : Id → List Ty}

/-- The query has the type of the kind where this is one of tuples or of sets, and its wrappers of
type parameters (`WrapsOk`). -/
def PartsOk (D : List Data) (nm : Id → Id) (k : LK) : Prop :=
  (match k with
  | .tuple _ | .mset _ _ | .mmap _ _ _ _ => FragTy D (kindLowTy nm k)
  | _ => True) ∧ WrapsOk D nm k

omit [FunTyping] in
theorem partsOk_of_frag {k : LK} (h : FragTy D (kindLowTy nm k)) (hw : WrapsOk D nm k) :
    PartsOk D nm k := by
  cases k <;> first | exact ⟨h, hw⟩ | exact ⟨trivial, hw⟩

/-- The value is of the type in the query of the values of the kind. -/
def LowTyped (D : List Data) (nm : Id → Id) (k : LK) (w : Value) : Prop := HasV D w (kindLowTy nm k)

/-- The values of the kinds of `E` have lowerings of the types of the kinds in the query, where their
values of quotients are their own representatives. -/
theorem lowersTo_typed (hD : KindData D K E nm) (hDO : DataOk D) (hKF : KindsFn K.kinds)
    (hK : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hI : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) :
    LowersTo K Cd C CT E (LowTyped D nm) (PartsOk D nm) := by
  have hF : FoCtors E K.kinds := ⟨hKF, fun c s tps ks hc hs =>
    let ⟨_, hc'⟩ := hK _ _ _ _ hc hs
    repKinds_foKs (by rw [repKinds_all]; exact (hD _ _ _ _ _ hc hs hc').1)⟩
  suffices H : ∀ {k : LK} {v : Value}, Has K.kinds ⟨Cd.code, fun _ => True, fun _ => True⟩ k v →
      (PartsOk D nm k → repKind E k = true → ∃ w, HasV D w (kindLowTy nm k) ∧ TOwn K C CT k v w) ∧
        ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (repKind E) = true →
          FragTys D (ks.map (kindLowTy nm)) → (∀ k ∈ ks, WrapsOk D nm k) →
            ∃ ws, HasVs D ws (ks.map (kindLowTy nm)) ∧
            TOwns K C CT ks vs ws from fun k v hG hk h => (H h).1 hG hk
  intro k v h
  induction h with
  | int n => exact ⟨fun _ _ => ⟨.IntV n, trivial, .scalar rfl ⟨⟨_, rfl⟩, rfl⟩⟩, fun _ _ h => by cases h⟩
  | bool b => exact ⟨fun _ _ => ⟨.BoolV b, trivial, .scalar rfl ⟨⟨_, rfl⟩, rfl⟩⟩, fun _ _ h => by cases h⟩
  | @real n d h =>
    exact ⟨fun _ _ => ⟨.RealV n d, rat_of_canon h.1 h.2, .scalar rfl ⟨⟨_, _, rfl, h⟩, rfl⟩⟩,
      fun _ _ h => by cases h⟩
  | @str cs h =>
    exact ⟨fun _ _ => ⟨.StringV cs, h, .scalar rfl ⟨⟨_, rfl, h⟩, rfl⟩⟩, fun _ _ h => by cases h⟩
  | @bv s w x h =>
    exact ⟨fun _ _ => ⟨.BVV s w x, ⟨rfl, rfl, h⟩, .scalar rfl ⟨⟨_, rfl, h⟩, rfl⟩⟩, fun _ _ h => by cases h⟩
  | @char c h =>
    have hb : BvOk 16 c := ⟨by decide, h.1, by
      have : (2 : Int) ^ (16 : Int).toNat = 65536 := by decide
      omega⟩
    exact ⟨fun _ _ => ⟨.BVV false 16 c, ⟨rfl, rfl, hb⟩, .scalar rfl ⟨_, rfl, rfl, hb⟩⟩,
      fun _ _ h => by cases h⟩
  | @sbv w x h =>
    exact ⟨fun _ _ => ⟨.BVV false w x, ⟨rfl, rfl, h⟩, .scalar rfl ⟨_, rfl, rfl, h⟩⟩, fun _ _ h => by cases h⟩
  | @wrap w i =>
    refine ⟨fun hT _ => ?_, fun _ _ h => by cases h⟩
    obtain ⟨⟨d, j, f, hf, hd⟩, -⟩ := hT.2 w.2 (by simp [wrapsIn])
    exact ⟨.ADTV w.2 [] [.IntV i], ⟨rfl, d, j, _, hf, hd, by simp [HasVs, HasV]⟩,
      .scalar rfl ⟨i, [], rfl, rfl⟩⟩
  | tupleNil =>
    refine ⟨fun hT _ => ⟨.TupleV [], ⟨hT.1, trivial⟩, .tuple .nil⟩, fun ks vs h1 h2 _ _ _ => ?_⟩
    cases h1; cases h2
    exact ⟨[], trivial, .nil⟩
  | tupleCons _ _ ih ihr =>
    refine (fun h => ⟨fun hT hk => ?_, h⟩) ?_
    · intro ks vs h1 h2 hk hF hW
      cases h1; cases h2
      simp only [List.all_cons, Bool.and_eq_true] at hk
      obtain ⟨w, a1, a2⟩ := ih.1 (partsOk_of_frag hF.1 (hW _ (.head _))) hk.1
      obtain ⟨ws, b1, b2⟩ := ihr.2 _ _ rfl rfl hk.2 hF.2 fun k hk => hW k (.tail _ hk)
      exact ⟨w :: ws, ⟨a1, b1⟩, .cons a2 b2⟩
    · have hW := wrapsOk_tuple hT.2
      have hT : FragTy D (kindLowTy nm (.tuple _)) := hT.1
      have hF := (fragTy_tuple hT).1
      rw [kindLowTys_map] at hF
      obtain ⟨ws, h1, h2⟩ := h _ _ rfl rfl (repKind_tuple.symm.trans hk) (fragTys_iff.mpr hF) hW
      exact ⟨.TupleV ws, by rw [kindLowTy, kindLowTys_map] at hT ⊢; exact ⟨hT, h1⟩, .tuple h2⟩
  | @mset e A A' xs _ _ _ _ ih =>
    refine ⟨fun hT hk => ?_, fun _ _ h => by cases h⟩
    have hW := wrapsOk_set hT.2
    have hT : FragTy D (.SetType (kindLowTy nm e)) := hT.1
    obtain ⟨ws, h⟩ := pm_ex (R := fun x w => HasV D w (kindLowTy nm e) ∧ TOwn K C CT e x w)
      fun x hx => (ih x hx).1 (partsOk_of_frag hT.1 hW) hk
    classical
    let f : Value → Value := fun x' => if h : ∃ x ∈ xs, TOwn K C CT e x x' then h.choose else x'
    have hf : ∀ x' ∈ ws, f x' ∈ xs ∧ TOwn K C CT e (f x') x' := fun x' hx' => by
      have h' : ∃ x ∈ xs, TOwn K C CT e x x' := let ⟨x, hx, r⟩ := h.2 x' hx'; ⟨x, hx, r.2⟩
      simp only [f, dite_eq_left h']
      exact h'.choose_spec
    refine ⟨.SetV (kindLowTy nm e) ws, ⟨erase_frag hT.1, hT, hasVall_iff.mpr fun w hw => ?_⟩,
      .set (pm_mono (fun _ _ h => h.2.vk) h) f (fun x' hx' => (hf x' hx').1) fun x' hx' => (hf x' hx').2⟩
    obtain ⟨_, -, h, -⟩ := h.2 w hw
    exact h
  | @mmap k w A B A' B' xs d hk' _ _ _ _ _ _ ihk ihw ihd =>
    refine ⟨fun hT hk => ?_, fun _ _ h => by cases h⟩
    have hW := wrapsOk_map hT.2
    have hT : FragTy D (.MapType (kindLowTy nm k) (kindLowTy nm w)) := hT.1
    simp only [repKind, Bool.and_eq_true] at hk
    have ht : countless (erase (kindLowTy nm k)) = true := by
      rw [erase_frag hT.1]; exact countless_kindLowTy hk.2.2
    replace hk := hk.1
    have hfo := repKind_foK hk.1
    obtain ⟨d', hd1, hd2⟩ := ihd.1 (partsOk_of_frag hT.2.1 hW.2) hk.2
    obtain ⟨xs', h, he⟩ := lowering_maps
      (Rk := fun x x' => HasV D x' (kindLowTy nm k) ∧ Own.VK K C k x x' CT)
      (Rw := fun x x' => HasV D x' (kindLowTy nm w) ∧ Own.VK K C w x x' CT)
      (Pk := TOwn K C CT k) (Pw := TOwn K C CT w)
      (fun a a' b b' fa fb h1 h2 => Own.vk_keepsD hI hF hfo a a' b b' fa fb h1.2 h2.2)
      (fun x y x' h he => ⟨h.1, Own.vk_leftD k x y x' h.2 he⟩) ⟨hd1, hd2.vk⟩
      (fun a b m => has_foV hF (hk' a b m) hfo)
      fun a b m =>
        let ⟨a', a1, a2⟩ := (ihk a b m).1 (partsOk_of_frag hT.1 hW.1) hk.1
        let ⟨b', b1, b2⟩ := (ihw a b m).1 (partsOk_of_frag hT.2.1 hW.2) hk.2
        ⟨⟨a', ⟨a1, a2.vk⟩, a2⟩, b', ⟨b1, b2.vk⟩, b2⟩
    classical
    let P : Value → Value → Value × Value → Prop := fun a' b' p =>
      MapEntry.MapEntry p.1 p.2 ∈ xs ∧ TOwn K C CT k p.1 a' ∧ TOwn K C CT w p.2 b'
    let g : Value → Value → Value × Value := fun a' b' =>
      if h : ∃ p, P a' b' p then h.choose else (a', b')
    have hg : ∀ a' b', MapEntry.MapEntry a' b' ∈ xs' → P a' b' (g a' b') := fun a' b' m => by
      have h' : ∃ p, P a' b' p := let ⟨a, b, m, r1, r2⟩ := he a' b' m; ⟨(a, b), m, r1, r2⟩
      simp only [g, dite_eq_left h']
      exact h'.choose_spec
    refine ⟨.MapV (kindLowTy nm k) (kindLowTy nm w) xs' d', ⟨erase_frag hT.1, erase_frag hT.2.1, hT.1,
      hT.2.1, hT.2.2, hd1, hasEs_iff.mpr fun e he => ?_⟩,
      .map ⟨K.keyTag_countless _ ht, lookRel_mono (fun _ _ h => h.2) (fun _ _ h => h.2) h⟩ (fun a' b' => (g a' b').1)
        (fun a' b' => (g a' b').2) (fun a' b' m => (hg a' b' m).1) (fun a' b' m => (hg a' b' m).2.1)
        (fun a' b' m => (hg a' b' m).2.2) hd2⟩
    obtain ⟨a', b'⟩ := e
    refine ⟨?_, ?_⟩
    · obtain ⟨_, -, r, -⟩ := h.2.2.1 a' (by rw [entryKeys_eq_map]; exact List.mem_map.mpr ⟨_, he, rfl⟩)
      exact r.1
    · obtain ⟨_, r⟩ := h.2.2.2 a' b' he
      exact r.1
  | @data s c tps ks vs hc h hd ih =>
    refine ⟨fun _ hk => ?_, fun _ _ h => by cases h⟩
    obtain ⟨c', hc'⟩ := hK _ _ _ _ hc hk
    obtain ⟨he, ⟨d, i, fs, hf, hnm, hfs⟩, hwk⟩ := hD _ _ _ _ _ hc hk hc'
    have hF : FragTys D (ks.map (kindLowTy nm)) := by
      rw [← hfs, fragTys_iff]
      intro T hT
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hT
      obtain ⟨hdm, hcm⟩ := findCtor_spec hf
      exact hDO.fields d hdm _ (List.mem_of_getElem? hcm) f hf'
    obtain ⟨ws, h1, h2⟩ := ih.2 _ _ rfl rfl he hF hwk
    rw [← hfs] at h1
    exact ⟨.ADTV c' [] ws, ⟨rfl, d, i, fs, hf, hnm, h1⟩, .data hc' hc h2⟩
  | _ => exact ⟨fun _ h => by simp [repKind] at h, fun _ _ h => by cases h⟩

end

mutual
/-- The kinds of the arguments and results of a dispatcher whose applications agree by the classes of
their values: integers, Booleans, codes of function values, and tuples of these. Arguments of one
lowering are then of one class, and so are the results, which are of one lowering. -/
def clsLK : LK → Bool
  | .int | .bool | .code _ => true
  | .tuple ks => clsLKs ks
  | _ => false
/-- `clsLK` of each kind. -/
def clsLKs : List LK → Bool
  | [] => true
  | k :: ks => clsLK k && clsLKs ks
end

mutual
/-- The kind has codes of function values in it. -/
def codeIn : LK → Bool
  | .code _ => true
  | .tuple ks => codeIns ks
  | _ => false
/-- `codeIn` of some kind. -/
def codeIns : List LK → Bool
  | [] => false
  | k :: ks => codeIn k || codeIns ks
end

mutual
/-- The dispatchers of the codes of function values in the kind. -/
def codesIn : LK → List Id
  | .code g => [g]
  | .tuple ks => codesIns ks
  | _ => []
/-- `codesIn` of each kind. -/
def codesIns : List LK → List Id
  | [] => []
  | k :: ks => codesIn k ++ codesIns ks
end

theorem clsLKs_all : ∀ ks : List LK, clsLKs ks = ks.all clsLK
  | [] => rfl
  | k :: ks => by rw [clsLKs, clsLKs_all ks]; rfl

mutual
/-- **A value of a kind of `clsLK` has one lowering** where each function value has one code. -/
theorem vk_cls_unique {K : CMap} {C : Codes} {CT : DCodes}
    (hu : ∀ g v v' w', VK K C (.code g) v v' CT → VK K C (.code g) v w' CT → v' = w') :
    ∀ {k : LK}, clsLK k = true → ∀ {v v' w' : Value}, VK K C k v v' CT → VK K C k v w' CT → v' = w'
  | .int, _, _, _, _, h1, h2 => by simp only [VK] at h1 h2; rw [h1.2, h2.2]
  | .bool, _, _, _, _, h1, h2 => by simp only [VK] at h1 h2; rw [h1.2, h2.2]
  | .code g, _, _, _, _, h1, h2 => hu g _ _ _ h1 h2
  | .tuple ks, hk, v, v', w', h1, h2 => by
    cases v <;> cases v' <;> cases w' <;> simp only [VK] at h1 h2
    exact congrArg Value.TupleV (vks_cls_unique hu hk h1 h2)
/-- `vk_cls_unique` of each value. -/
theorem vks_cls_unique {K : CMap} {C : Codes} {CT : DCodes}
    (hu : ∀ g v v' w', VK K C (.code g) v v' CT → VK K C (.code g) v w' CT → v' = w') :
    ∀ {ks : List LK}, clsLKs ks = true → ∀ {vs vs' ws' : List Value}, VKs K C ks vs vs' CT →
      VKs K C ks vs ws' CT → vs' = ws'
  | [], _, [], [], [], _, _ => rfl
  | k :: ks, hk, _ :: _, _ :: _, _ :: _, h1, h2 => by
    simp only [clsLKs, Bool.and_eq_true] at hk
    simp only [VKs] at h1 h2
    rw [vk_cls_unique hu hk.1 h1.1 h2.1, vks_cls_unique hu hk.2 h1.2 h2.2]
  | [], _, [], [], _ :: _, _, h | [], _, [], _ :: _, _, h, _ | [], _, _ :: _, _, _, h, _
  | _ :: _, _, [], _, _, h, _ | _ :: _, _, _ :: _, [], _, h, _
  | _ :: _, _, _ :: _, _ :: _, [], _, h => by simp [VKs] at h
end

section
variable [FunTyping] {D : List Data} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals} {nm : Id → Id}

mutual
/-- The values of the kinds of `clsLK` are their own representatives, and they have lowerings of the
types of the kinds in the query, where their function values have codes. -/
theorem lowersTo_cls (hc : ∀ g v, Cd.code g v → ∃ j, Own.CodeR (codesAt CT g C) v (.IntV j)) :
    ∀ {k : LK}, clsLK k = true → ∀ {v : Value}, Has K.kinds Cd k v → PartsOk D nm k →
      ∃ w, HasV D w (kindLowTy nm k) ∧ TOwn K C CT k v w ∧ RepV C.rep v v
  | .int, _, _, .int n, _ => ⟨.IntV n, trivial, .scalar rfl ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl⟩
  | .bool, _, _, .bool b, _ => ⟨.BoolV b, trivial, .scalar rfl ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl⟩
  | .code g, _, _, .code h, _ => by
    obtain ⟨j, hj⟩ := hc g _ h
    refine ⟨.IntV j, trivial, .scalar rfl hj, .leaf ?_⟩
    cases hj; rfl
  | .tuple ks, hk, _, h, hp => by
    simp only [clsLK] at hk
    have hW := wrapsOk_tuple hp.2
    have hT : FragTy D (kindLowTy nm (.tuple ks)) := hp.1
    have hF := (fragTy_tuple hT).1
    rw [kindLowTys_map] at hF
    obtain ⟨vs, ws, rfl, h1, h2, h3⟩ := lowersTo_clss hc hk h (fragTys_iff.mpr hF) hW
    exact ⟨.TupleV ws, by rw [kindLowTy, kindLowTys_map] at hT ⊢; exact ⟨hT, h1⟩, .tuple h2, .tuple h3⟩
  | .prim, hk, _, _, _ | .any, hk, _, _, _ | .data _, hk, _, _, _ | .wrap _, hk, _, _, _
  | .mset _ _, hk, _, _, _ | .mmap _ _ _ _, hk, _, _, _ | .bv _ _, hk, _, _, _ | .char, hk, _, _, _
  | .real, hk, _, _, _ | .unit, hk, _, _, _ | .sbv _, hk, _, _, _ | .fn _ _, hk, _, _, _
  | .fp _ _, hk, _, _, _ | .rm, hk, _, _, _ | .str, hk, _, _, _ | .tupd _ _, hk, _, _, _ => by
    simp [clsLK] at hk
/-- `lowersTo_cls` position by position. -/
theorem lowersTo_clss (hc : ∀ g v, Cd.code g v → ∃ j, Own.CodeR (codesAt CT g C) v (.IntV j)) :
    ∀ {ks : List LK}, clsLKs ks = true → ∀ {v : Value}, Has K.kinds Cd (.tuple ks) v →
      FragTys D (ks.map (kindLowTy nm)) → (∀ k ∈ ks, WrapsOk D nm k) →
      ∃ vs ws, v = .TupleV vs ∧ HasVs D ws (ks.map (kindLowTy nm)) ∧ TOwns K C CT ks vs ws ∧
        RepVs C.rep vs vs
  | [], _, _, .tupleNil, _, _ => ⟨[], [], rfl, trivial, .nil, .nil⟩
  | k :: ks, hk, _, .tupleCons h hr, hF, hW => by
    simp only [clsLKs, Bool.and_eq_true] at hk
    obtain ⟨w, a1, a2, a3⟩ := lowersTo_cls hc hk.1 h (partsOk_of_frag hF.1 (hW _ (.head _)))
    obtain ⟨vs, ws, e, b1, b2, b3⟩ := lowersTo_clss hc hk.2 hr hF.2 fun k hk => hW k (.tail _ hk)
    cases e
    exact ⟨_, w :: ws, rfl, ⟨a1, b1⟩, .cons a2 b2, .cons a3 b3⟩
end

/-- `lowersTo_cls` with a tight lowering. -/
theorem tvk_cls (hc : ∀ g v, Cd.code g v → ∃ j, Own.CodeR (codesAt CT g C) v (.IntV j)) {k : LK}
    (hk : clsLK k = true) {v : Value} (h : Has K.kinds Cd k v) (hp : PartsOk D nm k) :
    ∃ w, LowTyped D nm k w ∧ TVK K C CT k v w :=
  let ⟨w, h1, h2, h3⟩ := lowersTo_cls hc hk h hp
  ⟨w, h1, v, h3, h2⟩

end
end Inox.Joined
