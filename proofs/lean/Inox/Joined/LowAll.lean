/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ElemLow
import Inox.Joined.ElemGuard
import Inox.TypedTerms.SetParts

/-!
# One lowering along types

`lowA` lowers a value of the input along its type: through the components of tuples, the elements
of sets, the entries of maps, the wrappers of type parameters, the codes of function values and the
fields of datatypes, which may be of any of these types, at the type arguments of the datatype. A
value of a type that has a kind (`kA`), and its normal form for the equality of the semantics, is
related by it to what it is lowered to (`lowA_vk`), which is a value of the type that `lowTyA`
gives (`lowA_hasV`).
-/

namespace Inox.Joined

set_option linter.unusedSectionVars false

open Inox.Semantics Inox.Bridge Inox.Lowered Logos
open Inox.Simplified (OfTy OfTys substParams)
open Inox.Encoded (IsPrim)

/-! ## Values that are lowered to one normal form -/

mutual
/-- The keys of maps in a kind have kinds without function values, and its values have kinds. -/
def keysFo (E : Id → Bool) : LK → Bool
  | .any => false
  | .mset _ e => keysFo E e
  | .mmap _ _ k w => foK E k && keysFo E k && keysFo E w
  | .tuple ks | .tupd _ ks => keysFos E ks
  | _ => true
/-- `keysFo` of each kind. -/
def keysFos (E : Id → Bool) : List LK → Bool
  | [] => true
  | k :: ks => keysFo E k && keysFos E ks
end

/-- What `R` relates `x` to, it relates to each value of the same normal form that it relates to
something. -/
def RightD (R : Value → Value → Prop) : Prop :=
  ∀ x x' y y', R x x' → R y y' → canonD x' = canonD y' → R x y'

theorem pm_rightD {R : Value → Value → Prop} (hR : RightD R) {A A' : Ty} {xs xs' ys ys' : List Value}
    (hx : Pm R xs xs') (hy : Pm R ys ys') (he : canonD (.SetV A xs') = canonD (.SetV A' ys')) :
    Pm R xs ys' := by
  obtain ⟨h1, h2⟩ := canonD_set_eq.mp he
  refine ⟨fun x hm => ?_, fun y' hm => ?_⟩
  · obtain ⟨x', hx', r⟩ := hx.1 x hm
    obtain ⟨y', hy', e⟩ := h1 x' hx'
    obtain ⟨y, -, r'⟩ := hy.2 y' hy'
    exact ⟨y', hy', hR _ _ _ _ r r' e.symm⟩
  · obtain ⟨x', hx', e⟩ := h2 y' hm
    obtain ⟨x, hx2, r⟩ := hx.2 x' hx'
    obtain ⟨y, -, r'⟩ := hy.2 y' hm
    exact ⟨x, hx2, hR _ _ _ _ r r' e⟩

theorem lookRel_rightD {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) (lk : LeftD Rk)
    (rk : RightD Rk) (lw : LeftD Rw) (rw' : RightD Rw) {A B A' B' : Ty}
    {xs xs' ys ys' : List MapEntry} {d d' e e' : Value} (hx : LookRel Rk Rw xs d xs' d')
    (hy : LookRel Rk Rw ys e ys' e')
    (he : canonD (.MapV A B xs' d') = canonD (.MapV A' B' ys' e')) : LookRel Rk Rw xs d ys' e' := by
  have hg := mget_canonD he
  have hR : ∀ a', ∃ b, Rw b (mget ys' e' a') := fun a' => by
    rcases mget_mem ys' e' a' with h | ⟨b, h, -⟩
    · exact ⟨e, by rw [h]; exact hy.1⟩
    · exact hy.2.2.2 _ _ h
  have hT : ∀ {v a'}, Rw v (mget xs' d' a') → Rw v (mget ys' e' a') := fun {v a'} h =>
    let ⟨_, h'⟩ := hR a'
    rw' _ _ _ _ h h' (hg a')
  refine ⟨rw' _ _ _ _ hx.1 hy.1 (canonD_map_get.mp he).1, fun a ha hn => ?_, fun a' ha => ?_,
    hy.2.2.2⟩
  · obtain ⟨a', r1, r2⟩ := hx.2.1 a ha hn
    exact ⟨a', r1, hT r2⟩
  · obtain ⟨a, fa, r1, -⟩ := hy.2.2.1 a' ha
    by_cases h0 : ∃ b' ∈ entryKeys xs', canonD b' = canonD a'
    · obtain ⟨b', hb, e1⟩ := h0
      obtain ⟨b, fb, r2, r3⟩ := hx.2.2.1 b' hb
      exact ⟨b, fb, rk _ _ _ _ r2 r1 e1, hT (by rwa [mget_congr e1] at r3)⟩
    · refine ⟨a, fa, r1, hT ?_⟩
      by_cases h1 : canonD (mget xs d a) = canonD d
      · rw [mget_none h0]; exact lw _ _ _ hx.1 h1.symm
      · obtain ⟨b, hb, e1⟩ : ∃ b ∈ entryKeys xs, canonD b = canonD a := by
          by_contra h2; exact h1 (by rw [mget_none h2])
        obtain ⟨b', r2, r3⟩ := hx.2.1 b hb (by rwa [mget_congr e1])
        rwa [mget_congr e1, mget_congr ((hk _ _ _ _ fa fa (lk _ _ _ r2 e1) r1).mp rfl)] at r3

section RightD
variable {K : CMap} {C : Codes} {CT : DCodes} {E : Id → Bool}

theorem rels_rightD {R : LK → Value → Value → Prop} (hR : ∀ k, keysFo E k = true → RightD (R k)) :
    ∀ {ks : List LK} {xs xs' ys ys' : List Value}, keysFos E ks = true → Rels R ks xs xs' →
      Rels R ks ys ys' → canonDs xs' = canonDs ys' → Rels R ks xs ys'
  | [], [], [], [], [], _, _, _, _ => trivial
  | _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, hk, hx, hy, h => by
    simp only [canonDs, List.cons.injEq] at h
    simp only [keysFos, Bool.and_eq_true] at hk
    exact ⟨hR _ hk.1 _ _ _ _ hx.1 hy.1 h.1, rels_rightD hR hk.2 hx.2 hy.2 h.2⟩
  | [], _ :: _, _, _, _, _, h, _, _ | [], [], _ :: _, _, _, _, h, _, _
  | _ :: _, [], _, _, _, _, h, _, _ | _ :: _, _ :: _, [], _, _, _, h, _, _ => h.elim
  | [], [], [], _ :: _, _, _, _, h, _ | [], [], [], [], _ :: _, _, _, h, _
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h, _ => h.elim

theorem vkn_rightD (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hKeep : ∀ k, foK E k = true → KeepsD fun a b => VK K C k a b CT)
    (hKeys : ∀ c s tps ks, K.kinds c = some (s, tps, ks) → keysFos E ks = true) :
    ∀ (n : Nat) (k : LK), keysFo E k = true → RightD (VKn K C CT n k)
  | 0, _, _ => fun _ _ _ _ h _ _ => h.elim
  | n + 1, k, hf => by
    have ih := vkn_rightD hK hKeep hKeys n
    intro x x' y y' hx hy he
    cases k
    case any => simp [keysFo] at hf
    case data s =>
      cases hx with
      | mk hc hk hs =>
        cases hy with
        | mk hc' hk' hs' =>
          simp only [canonD, Value.ADTV.injEq, true_and] at he
          obtain ⟨rfl, he⟩ := he
          obtain rfl := hK _ _ _ hc hc'
          rw [hk] at hk'; cases hk'
          exact .mk hc hk (rels_rightD ih (hKeys _ _ _ _ hk) hs hs' he)
    case tuple ks =>
      cases x <;> cases x' <;> try exact hx.elim
      cases y <;> cases y' <;> try exact hy.elim
      simp only [canonD, Value.TupleV.injEq] at he
      exact rels_rightD ih hf hx hy he
    case tupd c ks =>
      cases x <;> cases x' <;> try exact hx.elim
      cases y <;> cases y' <;> try exact hy.elim
      simp only [canonD, Value.ADTV.injEq, true_and] at he
      exact ⟨hy.1, rels_rightD ih hf hx.2 hy.2 he.2⟩
    case mset A e =>
      cases x <;> cases x' <;> try exact hx.elim
      cases y <;> cases y' <;> try exact hy.elim
      exact pm_rightD (ih e hf) hx hy he
    case mmap A B k w =>
      cases x <;> cases x' <;> try exact hx.elim
      cases y <;> cases y' <;> try exact hy.elim
      simp only [keysFo, Bool.and_eq_true] at hf
      exact lookRel_rightD (fun _ _ _ _ fa fb h1 h2 => hKeep k hf.1.1 _ _ _ _ fa fb
        (vk_iff_vkw.mpr ⟨n, h1⟩) (vk_iff_vkw.mpr ⟨n, h2⟩)) (vkn_leftD n k) (ih k hf.1.2)
        (vkn_leftD n w) (ih w hf.2) hx hy he
    case wrap w =>
      obtain ⟨i, tps, rfl, rfl⟩ := hx
      obtain ⟨i', tps', rfl, rfl⟩ := hy
      simp only [canonD, canonDs, Value.ADTV.injEq, List.cons.injEq, Value.IntV.injEq, true_and,
        and_true] at he
      subst he
      exact ⟨_, _, rfl, rfl⟩
    case fn g m =>
      have h0 := hx
      obtain ⟨j, ps, -, rfl, -⟩ := hx
      rw [canonD_clo_eq he]; exact h0
    case code g =>
      have h0 := hx
      cases (hx : CodeR _ _ _) with
      | mk hj hb => rw [canonD_prim_eq rfl he]; exact h0
    case unit =>
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hy
      exact ⟨rfl, rfl⟩
    all_goals
      have hp : IsPrim x' = true := by
        first
          | (rw [hx.2]; exact hx.1)
          | (obtain ⟨⟨_, rfl⟩, rfl⟩ := hx; rfl)
          | (obtain ⟨⟨_, _, rfl⟩, rfl⟩ := hx; rfl)
          | (obtain ⟨_, _, rfl⟩ := hx; rfl)
      rw [canonD_prim_eq hp he]; exact hx

/-- At the kinds of maps with first-order keys, a value is lowered to each of the values of one normal
form that values of the kind are lowered to. -/
theorem vk_rightD (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hKeep : ∀ k, foK E k = true → KeepsD fun a b => VK K C k a b CT)
    (hKeys : ∀ c s tps ks, K.kinds c = some (s, tps, ks) → keysFos E ks = true) {k : LK}
    (hf : keysFo E k = true) : RightD fun a b => VK K C k a b CT := by
  intro x x' y y' h1 h2 he
  obtain ⟨n, h1⟩ := vk_iff_vkw.mp h1
  obtain ⟨m, h2⟩ := vk_iff_vkw.mp h2
  exact vk_iff_vkw.mpr ⟨max n m, vkn_rightD hK hKeep hKeys _ k hf _ _ _ _
    (vkn_le (Nat.le_max_left _ _) h1) (vkn_le (Nat.le_max_right _ _) h2) he⟩

end RightD

/-- The entries whose key is not of the class of an earlier one. -/
noncomputable def dedupE (es : List MapEntry) : List MapEntry :=
  dedupTr (fun e => canonD (entryKey e)) es

theorem keyCls_filter {c : Value} {p : MapEntry → Bool} {es : List MapEntry}
    (h : ∀ e, canonD (entryKey e) = c → p e = true) : keyCls c (es.filter p) = keyCls c es := by
  simp only [keyCls, List.filter_filter]
  refine List.filter_congr fun e _ => ?_
  by_cases he : canonD (entryKey e) = c
  · simp [he, h e he]
  · simp [he]

/-- The entries of keys that come earlier don't change the lookups. -/
theorem mget_dedupE (d a : Value) : ∀ es : List MapEntry, mget (dedupE es) d a = mget es d a := by
  have key : ∀ es : List MapEntry,
      (keyCls (canonD a) (dedupE es)).head? = (keyCls (canonD a) es).head? := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [dedupE, dedupTr] at ih ⊢
      by_cases he : canonD (entryKey e) = canonD a
      · simp [keyCls, he]
      · have h1 : ∀ l : List MapEntry, keyCls (canonD a) (e :: l) = keyCls (canonD a) l := fun l => by
          simp [keyCls, he]
        rw [h1, h1, keyCls_filter (fun e' h' => by simpa using fun h => he (h.symm.trans h')), ih]
  intro es
  simp only [mget, clsVal, key es]

/-- Dropping the entries of keys that come earlier keeps the lookups that `LookRel` relates. -/
theorem lookRel_dedup {Rk Rw : Value → Value → Prop} {es es' : List MapEntry} {d d' : Value}
    (h : LookRel Rk Rw es d es' d') : LookRel Rk Rw es d (dedupE es') d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun a ha hn => ?_, fun a' ha => ?_, fun a' b' hm => h4 a' b' (dedupTr_sub _ hm)⟩
  · obtain ⟨a', r1, r2⟩ := h2 a ha hn
    exact ⟨a', r1, by rwa [mget_dedupE]⟩
  · have ha' : a' ∈ entryKeys es' := by
      obtain ⟨w, hw⟩ := entryKeys_mem ha
      rw [entryKeys_eq_map]
      exact List.mem_map.mpr ⟨_, dedupTr_sub _ hw, rfl⟩
    obtain ⟨a, r0, r1, r2⟩ := h3 a' ha'
    exact ⟨a, r0, r1, by rwa [mget_dedupE]⟩

/-- The fields of the constructor `c` of the datatype `s` at the type arguments `tps`. -/
def fieldsAt (cs : List Constructor) (ss : List ADTSort) (s : Id) (tps : List Ty) (c : Id) :
    List Ty :=
  match lookup_ctor cs c, lookup_sort ss s with
  | .Ok (.Constructor _ _ fs), .Ok (.Sort _ tparams _ _) =>
    (substParams (tparams.zip tps) fs).map paramTy
  | _, _ => []

/-- The datatype of Logos that `M` matches the datatype `T` of the input with, or its sort. -/
def lowDataA (M : List (Ty × Id)) (s : Id) (tps : List Ty) : Id :=
  match M.find? (fun p => Inox.Lowered.tyEq 100 p.1 (.ADTType s tps)) with
  | some (_, s') => s'
  | none => s

mutual
/-- The type of Logos of the values of the type of the input: as `lowTy`, where a datatype is
at any type arguments, and function values are the integers of their codes. -/
def lowTyA (τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Ty
  | .TypeParameter a => match τs.lookup a with
    | some s => .ADTType s []
    | none => .TypeParameter a
  | .ADTType s tps => .ADTType (lowDataA M s tps) []
  | .BVType _ w => .BVType false w
  | .CharType => .BVType false 16
  | .UnitType => .TupleType []
  | .FPType e s => .BVType false (e + s)
  | .RoundingModeType => .BVType false 3
  | .RefinementType _ T _ => lowTyA τs M T
  | .TupleType Ts => .TupleType (lowTysA τs M Ts)
  | .SetType A => .SetType (lowTyA τs M A)
  | .MapType A B => .MapType (lowTyA τs M A) (lowTyA τs M B)
  | .FunctionType _ _ | .PiType _ _ => .IntegerType
  | T => T
/-- `lowTyA` of each type. -/
def lowTysA (τs : List (Id × Id)) (M : List (Ty × Id)) : List Ty → List Ty
  | [] => []
  | T :: Ts => lowTyA τs M T :: lowTysA τs M Ts
end

mutual
/-- The kind of the values of a type of the input, where it has one: `dom` are the datatypes that
the link lowers, at their type arguments, whose kinds are those of the names `nm`, and `cg` gives
the dispatchers of the types of functions. -/
def kA (τ : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id)
    (cg : Ty → Option Id) : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .StringType => some .str
  | .CharType => some .char
  | .UnitType => some .unit
  | .RoundingModeType => some .rm
  | .BVType s w => if 0 < w then some (if s then .sbv w else .bv false w) else none
  | .FPType e s => if 0 < e + s then some (.fp e s) else none
  | .TypeParameter a => (τ.lookup a).map fun c => .wrap (a, c)
  | .ADTType s tps => if dom s tps then some (.data (nm s tps)) else none
  | .RefinementType _ T _ => kA τ dom nm cg T
  | .TupleType Ts => (kAs τ dom nm cg Ts).map .tuple
  | .SetType A => (kA τ dom nm cg A).map (.mset (some (erase A)))
  | .MapType A B => match kA τ dom nm cg A, kA τ dom nm cg B with
    | some k, some w => some (.mmap (some (erase A)) (some (erase B)) k w)
    | _, _ => none
  | .FunctionType As B => (cg (erase (.FunctionType As B))).map .code
  | _ => none
/-- `kA` of each type. -/
def kAs (τ : List (Id × Id)) (dom : Id → List Ty → Bool) (nm : Id → List Ty → Id)
    (cg : Ty → Option Id) : List Ty → Option (List LK)
  | [] => some []
  | T :: Ts => match kA τ dom nm cg T, kAs τ dom nm cg Ts with
    | some k, some ks => some (k :: ks)
    | _, _ => none
end

section Def
variable (cs : List Constructor) (ss : List ADTSort) (cd : Ty → Value → Int)
  (Kc : Id → List Ty → Option Id) (τ τs : List (Id × Id)) (M : List (Ty × Id))

mutual
/-- The value of the query of a value of the input of a type. The elements of a set, and the keys of a
map, are lowered without repeats: function values that are lowered to one code are one element. -/
noncomputable def lowA : Ty → Value → Value
  | .RefinementType _ T _, v => lowA T v
  | .TupleType Ts, .TupleV vs => .TupleV (lowAs Ts vs)
  | .SetType A, .SetV _ xs => .SetV (lowTyA τs M A) (dedupTr canonD (lowAl A xs))
  | .MapType A B, .MapV _ _ es d =>
    .MapV (lowTyA τs M A) (lowTyA τs M B) (dedupE (lowAe A B es)) (lowA B d)
  | .ADTType s tps, .ADTV c _ vs =>
    .ADTV ((Kc c (erase_all tps)).getD c) [] (lowAs (fieldsAt cs ss s tps c) vs)
  | .TypeParameter a, .GenericV b i => match τ.lookup a with
    | some c => .ADTV c [] [.IntV i]
    | none => .GenericV b i
  | T, .ClosureV ps b e => .IntV (cd T (.ClosureV ps b e))
  | T, v => lowerV (cd T) (fun _ => none) v
termination_by T v => (sizeOf v, sizeOf T)
/-- `lowA` position by position. -/
noncomputable def lowAs : List Ty → List Value → List Value
  | T :: Ts, v :: vs => lowA T v :: lowAs Ts vs
  | _, _ => []
termination_by Ts vs => (sizeOf vs, sizeOf Ts)
/-- `lowA` of each value, at one type. -/
noncomputable def lowAl (A : Ty) : List Value → List Value
  | [] => []
  | v :: vs => lowA A v :: lowAl A vs
termination_by vs => (sizeOf vs, sizeOf A)
/-- `lowA` of the keys and of the values of entries. -/
noncomputable def lowAe (A B : Ty) : List MapEntry → List MapEntry
  | [] => []
  | .MapEntry a b :: es => .MapEntry (lowA A a) (lowA B b) :: lowAe A B es
termination_by es => (sizeOf es, 0)
end

theorem lowAl_eq (A : Ty) : ∀ xs : List Value,
    lowAl cs ss cd Kc τ τs M A xs = xs.map (lowA cs ss cd Kc τ τs M A)
  | [] => by simp only [lowAl, List.map_nil]
  | x :: xs => by simp only [lowAl, List.map_cons, lowAl_eq A xs]

theorem lowAe_eq (A B : Ty) : ∀ es : List MapEntry, lowAe cs ss cd Kc τ τs M A B es =
    es.map fun e => .MapEntry (lowA cs ss cd Kc τ τs M A (entryKey e))
      (lowA cs ss cd Kc τ τs M B (entryVal e))
  | [] => by simp only [lowAe, List.map_nil]
  | .MapEntry a b :: es => by simp only [lowAe, List.map_cons, lowAe_eq A B es, entryKey, entryVal]
end Def

section Main
variable [Inox.Bridge.FunTyping] {K : CMap} {C : Codes} {CT : DCodes}
  {cs : List Constructor} {ss : List ADTSort} {cd : Ty → Value → Int}
  {Kc : Id → List Ty → Option Id} {τ τs : List (Id × Id)} {M : List (Ty × Id)}
  {dom : Id → List Ty → Bool} {nm : Id → List Ty → Id} {cg : Ty → Option Id} {D : List Data}

/-- A construction of a datatype, or its normal form, has fields of the types of the fields of its
constructor, or normal forms of such. -/
theorem rep_adt {s : Id} {tps : List Ty} {y : Value} (h : Rep cs ss (.ADTType s tps) y) :
    ∃ c t ys fs tparams inv eq, y = .ADTV c t ys ∧ (t = erase_all tps ∨ t = []) ∧
      lookup_ctor cs c = .Ok (.Constructor c s fs) ∧
      lookup_sort ss s = .Ok (.Sort s tparams inv eq) ∧ tparams.length = tps.length ∧
      List.Forall₂ (Rep cs ss) (fieldsAt cs ss s tps c) ys := by
  obtain ⟨v, h, hy⟩ := h
  cases h with
  | @adt c _ _ fs vs tparams inv eq hc hs hl hvs vtps he =>
    have key : ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
        List.Forall₂ (Rep cs ss) (fs.map paramTy) vs ∧
          List.Forall₂ (Rep cs ss) (fs.map paramTy) (canonDs vs) := by
      intro fs
      induction fs with
      | nil => intro vs h; cases h; exact ⟨.nil, .nil⟩
      | cons p fs ih =>
        intro vs h
        cases h with
        | cons h hs => exact ⟨.cons (rep_self h) (ih hs).1, .cons (rep_canon h) (ih hs).2⟩
    have hf : fieldsAt cs ss s tps c = (substParams (tparams.zip tps) fs).map paramTy := by
      simp only [fieldsAt, hc, hs]
    rcases hy with rfl | rfl
    · exact ⟨_, _, _, _, _, _, _, rfl, .inl he.symm, hc, hs, hl, hf ▸ (key hvs).1⟩
    · exact ⟨_, _, _, _, _, _, _, by simp only [canonD], .inr rfl, hc, hs, hl, hf ▸ (key hvs).2⟩

/-- A type without the refinements around it. -/
def bareTy : Ty → Ty
  | .RefinementType _ T _ => bareTy T
  | T => T

theorem bareTy_ne (x : Id) (U : Ty) (p : Expr) : ∀ T : Ty, bareTy T ≠ .RefinementType x U p
  | .RefinementType _ T _ => by simpa only [bareTy] using bareTy_ne x U p T
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ => by
    simp [bareTy]

/-- The refinements around a type change neither its kind nor the lowering of its values. -/
theorem bareTy_spec : ∀ T : Ty, kA τ dom nm cg (bareTy T) = kA τ dom nm cg T ∧
    lowTyA τs M (bareTy T) = lowTyA τs M T ∧
    (∀ v, lowA cs ss cd Kc τ τs M (bareTy T) v = lowA cs ss cd Kc τ τs M T v) ∧
    ∀ y, Rep cs ss T y → Rep cs ss (bareTy T) y
  | .RefinementType _ T _ => by
    obtain ⟨h1, h2, h3, h4⟩ := bareTy_spec T
    exact ⟨by simpa only [bareTy, kA] using h1, by simpa only [bareTy, lowTyA] using h2,
      fun v => by simpa only [bareTy, lowA] using h3 v, fun y h => h4 y (rep_refine h)⟩
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _ | .BagType _
  | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _ | .SigmaType _ _ =>
    ⟨rfl, rfl, fun _ => rfl, fun _ h => h⟩

/-- The constructions of the datatypes of `dom` are related at the kinds of their datatypes where
their fields are at the kinds of the types of the fields. -/
def DataVK (cs : List Constructor) (ss : List ADTSort) (K : CMap) (C : Codes) (CT : DCodes)
    (Kc : Id → List Ty → Option Id) (τ : List (Id × Id)) (dom : Id → List Ty → Bool)
    (nm : Id → List Ty → Id) (cg : Ty → Option Id) : Prop :=
  ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
    ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks ∧
      ∀ t vs ws, (t = erase_all tps ∨ t = []) → VKs K C ks vs ws CT →
        VK K C (.data (nm s tps)) (.ADTV c t vs)
          (.ADTV ((Kc c (erase_all tps)).getD c) [] ws) CT

/-- The values of the types with first-order kinds, and their normal forms, are first-order. -/
theorem lowA_foV {E : Id → Bool} (hE : ∀ s tps, dom s tps = true → E (nm s tps) = true →
      ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
        ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks ∧ foKs E ks = true) :
    ∀ (n : Nat) (y : Value) (T : Ty), sizeOf y < n → Rep cs ss T y → ∀ {k : LK},
      kA τ dom nm cg T = some k → foK E k = true → FoV y
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, y, T, hsz, hy, k, hk, hf => by
    have hl : ∀ (ys : List Value) (Ts : List Ty) (ks : List LK), (∀ x ∈ ys, sizeOf x < n) →
        List.Forall₂ (Rep cs ss) Ts ys → kAs τ dom nm cg Ts = some ks → foKs E ks = true →
        ∀ x ∈ ys, FoV x := by
      intro ys Ts ks hs h
      induction h generalizing ks with
      | nil => simp
      | @cons T y Ts ys h _ ih =>
        intro h1 h2
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        simp only [foKs, Bool.and_eq_true] at h2
        refine List.forall_mem_cons.mpr ⟨lowA_foV hE n y T (hs _ (.head _)) h hk1 h2.1,
          ih _ (fun x hx => hs x (.tail _ hx)) hks h2.2⟩
    obtain ⟨h1, -, -, h4⟩ := bareTy_spec (cs := cs) (ss := ss) (cd := fun _ _ => 0) (Kc := fun _ _ => none)
      (τ := τ) (τs := []) (M := []) (dom := dom) (nm := nm) (cg := cg) T
    replace hy := h4 y hy
    rw [← h1] at hk
    have hne := fun x U p => bareTy_ne x U p T
    clear h1 h4
    generalize bareTy T = T at hy hk hne
    cases T with
    | RefinementType x T p => exact absurd rfl (hne x T p)
    | TupleType Ts =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨ys, rfl, hys⟩ := rep_tuple hy
      refine .tuple (hl ys Ts ks (fun x hx => ?_) hys hks hf)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | SetType A =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨A', ys, rfl, hys⟩ := rep_set hy
      refine .set fun x hx => lowA_foV hE n x A ?_ (hys x hx) hkk hf
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.SetV.sizeOf_spec] at hsz
      omega
    | MapType A B =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next h1 h2 =>
      obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
      simp only [foK, Bool.and_eq_true] at hf
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
        have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      exact .map (lowA_foV hE n d B (by omega) hd h2 hf.2)
        (fun a b h => lowA_foV hE n a A (hs a b h).1 (hes a b h).1 h1 hf.1)
        (fun a b h => lowA_foV hE n b B (hs a b h).2 (hes a b h).2 h2 hf.2)
    | ADTType s tps =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      obtain ⟨c, t, ys, fs, _, _, _, rfl, -, hc, -, -, hys⟩ := rep_adt hy
      obtain ⟨ks, hks, hfo⟩ := hE s tps hd hf c fs hc
      refine .adt (hl ys _ ks (fun x hx => ?_) hys hks hfo)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega
    | FunctionType As B =>
      obtain ⟨h, -, rfl⟩ := Option.map_eq_some_iff.mp hk
      simp [foK] at hf
    | IntegerType | BooleanType | RealType | StringType | CharType | UnitType | RoundingModeType
    | BVType | FPType | TypeParameter =>
      have := rep_prim hy (fun x h => by cases h; rfl)
      cases this
      exact .prim rfl
    | _ => simp [kA] at hk

/-- Where the values of keys of maps are first-order and the lowering keeps their equality, a value of
a type with a kind, and its normal form, is related by the kind to what it is lowered to. -/
theorem lowA_vk {E : Id → Bool} (hE : ∀ s tps, dom s tps = true → E (nm s tps) = true →
      ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
        ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks ∧ foKs E ks = true)
    (hKeep : ∀ k, foK E k = true → KeepsD fun a b => VK K C k a b CT)
    (hKeys : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      ∀ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks → keysFos E ks = true)
    (hK : ∀ c d c', K c = some c' → K d = some c' → c = d)
    (hKeysK : ∀ c s tps ks, K.kinds c = some (s, tps, ks) → keysFos E ks = true)
    (hD : DataVK cs ss K C CT Kc τ dom nm cg)
    (hC : ∀ As B h ps b e, cg (erase (.FunctionType As B)) = some h →
      VK K C (.code h) (.ClosureV ps b e) (.IntV (cd (.FunctionType As B) (.ClosureV ps b e))) CT) :
    ∀ (n : Nat) (y : Value) (T : Ty), sizeOf y < n → Rep cs ss T y → ∀ {k : LK},
      kA τ dom nm cg T = some k → keysFo E k = true →
        VK K C k y (lowA cs ss cd Kc τ τs M T y) CT
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, y, T, hsz, hy, k, hk, hf => by
    have hl : ∀ (ys : List Value) (Ts : List Ty) (ks : List LK), (∀ x ∈ ys, sizeOf x < n) →
        List.Forall₂ (Rep cs ss) Ts ys → kAs τ dom nm cg Ts = some ks → keysFos E ks = true →
        VKs K C ks ys (lowAs cs ss cd Kc τ τs M Ts ys) CT := by
      intro ys Ts ks hs h
      induction h generalizing ks with
      | nil => intro h1 _; cases h1; simp only [lowAs, VKs]
      | @cons T y Ts ys h _ ih =>
        intro h1 h2
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        simp only [keysFos, Bool.and_eq_true] at h2
        simp only [lowAs, VKs]
        exact ⟨lowA_vk hE hKeep hKeys hK hKeysK hD hC n y T (hs _ (.head _)) h hk1 h2.1,
          ih _ (fun x hx => hs x (.tail _ hx)) hks h2.2⟩
    obtain ⟨h1, -, h3, h4⟩ := bareTy_spec (cs := cs) (ss := ss) (cd := cd) (Kc := Kc) (τ := τ) (τs := τs)
      (M := M) (dom := dom) (nm := nm) (cg := cg) T
    replace hy := h4 y hy
    rw [← h1] at hk
    rw [← h3]
    have hne := fun x U p => bareTy_ne x U p T
    clear h1 h3 h4
    generalize bareTy T = T at hy hk hne
    cases T with
    | RefinementType x T p => exact absurd rfl (hne x T p)
    | TupleType Ts =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨ys, rfl, hys⟩ := rep_tuple hy
      simp only [lowA, VK]
      refine hl ys Ts ks (fun x hx => ?_) hys hks hf
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | SetType A =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨A', ys, rfl, hys⟩ := rep_set hy
      simp only [lowA, VK, lowAl_eq]
      have h : ∀ x ∈ ys, VK K C k x (lowA cs ss cd Kc τ τs M A x) CT := fun x hx => by
        have := List.sizeOf_lt_of_mem hx
        simp only [Value.SetV.sizeOf_spec] at hsz
        exact lowA_vk hE hKeep hKeys hK hKeysK hD hC n x A (by omega) (hys x hx) hkk hf
      refine ⟨fun x hx => ?_, fun z hz => ?_⟩
      · obtain ⟨z, hz, he⟩ := dedupTr_cover canonD
          (List.mem_map_of_mem (f := lowA cs ss cd Kc τ τs M A) hx)
        exact ⟨z, hz, by
          obtain ⟨x', hx', rfl⟩ := List.mem_map.mp (dedupTr_sub _ hz)
          exact vk_rightD hK hKeep hKeysK (k := k) hf _ _ _ _ (h x hx) (h x' hx') he.symm⟩
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (dedupTr_sub _ hz)
        exact ⟨x, hx, h x hx⟩
    | MapType A B =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next h1 h2 =>
      obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
      simp only [keysFo, Bool.and_eq_true] at hf
      simp only [Value.MapV.sizeOf_spec] at hsz
      have hs : ∀ a b, MapEntry.MapEntry a b ∈ es → sizeOf a < n ∧ sizeOf b < n := fun a b h => by
        have := List.sizeOf_lt_of_mem h
        simp only [MapEntry.MapEntry.sizeOf_spec] at this
        omega
      simp only [lowA, VK, lowAe_eq]
      exact lookRel_dedup <| lookRel_map (hKeep _ hf.1.1) (fun a b hm =>
        ⟨lowA_foV hE n a A (hs a b hm).1 (hes a b hm).1 h1
            hf.1.1,
          lowA_vk hE hKeep hKeys hK hKeysK hD hC n a A (hs a b hm).1 (hes a b hm).1 h1 hf.1.2,
          lowA_vk hE hKeep hKeys hK hKeysK hD hC n b B (hs a b hm).2 (hes a b hm).2 h2 hf.2⟩)
        (lowA_vk hE hKeep hKeys hK hKeysK hD hC n d B (by omega) hd h2 hf.2)
    | ADTType s tps =>
      simp only [kA] at hk
      split at hk <;> cases hk
      next hd =>
      obtain ⟨c, t, ys, fs, _, _, _, rfl, ht, hc, -, -, hys⟩ := rep_adt hy
      obtain ⟨ks, hks, hvk⟩ := hD s tps hd c fs hc
      simp only [lowA]
      refine hvk t ys _ ht (hl ys _ ks (fun x hx => ?_) hys hks (hKeys s tps hd c fs hc ks hks))
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega
    | FunctionType As B =>
      obtain ⟨h, hh, rfl⟩ := Option.map_eq_some_iff.mp hk
      obtain ⟨x, hx, hy⟩ := hy
      cases hx
      obtain rfl : y = _ := by simpa only [canonD, or_self] using hy
      simp only [lowA]
      exact hC As B h _ _ _ hh
    | IntegerType | BooleanType | StringType =>
      cases hk; cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨⟨_, rfl⟩, by simp [lowA, lowerV]⟩
    | RealType =>
      cases hk; cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨⟨_, _, rfl⟩, by simp [lowA, lowerV]⟩
    | CharType | RoundingModeType =>
      cases hk; cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨_, rfl, by simp [lowA, lowerV]⟩
    | UnitType =>
      cases hk; cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨rfl, by simp [lowA, lowerV]⟩
    | BVType s w =>
      simp only [kA] at hk
      split at hk <;> cases hk
      cases rep_prim hy (fun x h => by cases h; rfl)
      cases s
      · exact ⟨⟨_, rfl⟩, by simp [lowA, lowerV]⟩
      · exact ⟨_, rfl, by simp [lowA, lowerV]⟩
    | FPType e s =>
      simp only [kA] at hk
      split at hk <;> cases hk
      cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨_, rfl, by simp [lowA, lowerV]⟩
    | TypeParameter a =>
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hk
      cases rep_prim hy (fun x h => by cases h; rfl)
      exact ⟨_, [], rfl, by simp [lowA, hc]⟩
    | _ => simp [kA] at hk

/-! ## The types that values are lowered to -/

mutual
/-- The type is lowered to a type of the query: as `ekTyOk`, with datatypes at any type arguments
and function values. -/
def tyOkA (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .CharType | .RoundingModeType
  | .FunctionType _ _ => true
  | .UnitType => (findTuple D []).isSome
  | .BVType _ w => decide (0 < w)
  | .FPType e s => decide (0 < e + s)
  | .TypeParameter a => match τ.lookup a, τs.lookup a with
    | some c, some s => wrapOk D c s && (findData D s).isSome && (foNames D).contains s
    | _, _ => false
  | .ADTType s tps =>
    (findData D (lowDataA M s tps)).isSome && (foNames D).contains (lowDataA M s tps)
  | .RefinementType _ T _ => tyOkA D τ τs M T
  | .TupleType Ts => tysOkA D τ τs M Ts && (findTuple D (trTs D (lowTysA τs M Ts))).isSome
  | .SetType A => tyOkA D τ τs M A
  | .MapType A B => tyOkA D τ τs M A && tyOkA D τ τs M B && infSort (trT D (lowTyA τs M A))
  | _ => false
/-- `tyOkA` of each type. -/
def tysOkA (D : List Data) (τ τs : List (Id × Id)) (M : List (Ty × Id)) : List Ty → Bool
  | [] => true
  | T :: Ts => tyOkA D τ τs M T && tysOkA D τ τs M Ts
end

mutual
theorem okA_eqTy (hF : FoData D) : ∀ {A : Ty}, tyOkA D τ τs M A = true →
    Fo (lowTyA τs M A) ∧ FoIn (foNames D) (lowTyA τs M A)
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ | .CharType, _
  | .RoundingModeType, _ | .UnitType, _ | .BVType _ _, _ | .FPType _ _, _
  | .FunctionType _ _, _ => by simp [lowTyA, Fo, FoIn, Fos, FoIns]
  | .TypeParameter _, h => by
    simp only [tyOkA] at h
    split at h
    · next c s hc hs =>
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      simp only [lowTyA, hs, Fo, FoIn]
      exact ⟨trivial, h.2⟩
    · cases h
  | .ADTType _ _, h => by
    simp only [tyOkA, Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨trivial, h.2⟩
  | .RefinementType _ T _, h => okA_eqTy hF (A := T) h
  | .TupleType Ts, h => by
    simp only [tyOkA, Bool.and_eq_true] at h
    exact okA_eqTys hF h.1
  | .SetType A, h => okA_eqTy hF (A := A) h
  | .MapType A B, h => by
    simp only [tyOkA, Bool.and_eq_true] at h
    have h1 := okA_eqTy hF h.1.1
    have h2 := okA_eqTy hF h.1.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  | .BagType _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [tyOkA] at h
theorem okA_eqTys (hF : FoData D) : ∀ {As : List Ty}, tysOkA D τ τs M As = true →
    Fos (lowTysA τs M As) ∧ FoIns (foNames D) (lowTysA τs M As)
  | [], _ => ⟨trivial, trivial⟩
  | A :: As, h => by
    simp only [tysOkA, Bool.and_eq_true] at h
    have h1 := okA_eqTy hF h.1
    have h2 := okA_eqTys hF h.2
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
end

/-- The types that elements are lowered to are of those that the semantics compares. -/
theorem okA_eq (hF : FoData D) {A : Ty} (h : tyOkA D τ τs M A = true) : EqTy D (lowTyA τs M A) :=
  ⟨(okA_eqTy hF h).1, .inr ⟨hF, (okA_eqTy hF h).2⟩⟩

mutual
/-- The types that `tyOkA` accepts are lowered to types of the bridge. -/
theorem okA_frag (hF : FoData D) : ∀ {A : Ty}, tyOkA D τ τs M A = true → FragTy D (lowTyA τs M A)
  | .IntegerType, _ | .BooleanType, _ | .RealType, _ | .StringType, _ | .FunctionType _ _, _ =>
    trivial
  | .CharType, _ => by simp [lowTyA, FragTy]
  | .RoundingModeType, _ => by simp [lowTyA, FragTy]
  | .UnitType, h => ⟨trivial, h⟩
  | .BVType _ _, h => by simpa [tyOkA, lowTyA, FragTy] using h
  | .FPType _ _, h => by simpa [tyOkA, lowTyA, FragTy] using h
  | .TypeParameter _, h => by
    simp only [tyOkA] at h
    split at h
    · next c s hc hs =>
      simp only [Bool.and_eq_true] at h
      simp only [lowTyA, hs, FragTy]
      exact h.1.2
    · cases h
  | .ADTType _ _, h => by
    simp only [tyOkA, Bool.and_eq_true] at h
    exact h.1
  | .RefinementType _ T _, h => okA_frag hF (A := T) h
  | .TupleType Ts, h => by
    simp only [tyOkA, Bool.and_eq_true] at h
    exact ⟨okA_frags hF h.1, h.2⟩
  | .SetType A, h => ⟨okA_frag hF (A := A) h, .inl (okA_eq hF h)⟩
  | .MapType A B, h => by
    simp only [tyOkA, Bool.and_eq_true] at h
    exact ⟨okA_frag hF h.1.1, okA_frag hF h.1.2, infSort_finite h.2, okA_eq hF h.1.1,
      okA_eq hF h.1.2⟩
  | .BagType _, h | .PropType, h | .PiType _ _, h | .SigmaType _ _, h => by simp [tyOkA] at h
theorem okA_frags (hF : FoData D) : ∀ {As : List Ty}, tysOkA D τ τs M As = true →
    FragTys D (lowTysA τs M As)
  | [], _ => trivial
  | A :: As, h => by
    simp only [tysOkA, Bool.and_eq_true] at h
    exact ⟨okA_frag hF h.1, okA_frags hF h.2⟩
end

/-- The constructors of the datatypes of `dom` are matched with constructors of the datatypes of
the query, of fields of the types that the types of their fields are lowered to. -/
def DataTyA (cs : List Constructor) (ss : List ADTSort) (D : List Data)
    (Kc : Id → List Ty → Option Id) (τ τs : List (Id × Id)) (M : List (Ty × Id))
    (dom : Id → List Ty → Bool) : Prop :=
  ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
    ∃ d i fs', findCtor D ((Kc c (erase_all tps)).getD c) = some (d, i, fs') ∧
      d.name = lowDataA M s tps ∧
      fs'.map Prod.snd = lowTysA τs M (fieldsAt cs ss s tps c) ∧
      tysOkA D τ τs M (fieldsAt cs ss s tps c) = true

/-- The values of a type that has a kind, and their normal forms, are lowered to values of the type
that `lowTyA` gives. -/
theorem lowA_hasV (hF : FoData D) (hD : DataTyA cs ss D Kc τ τs M dom)
    (hk : ∀ s tps, dom s tps = true → ∀ c fs, lookup_ctor cs c = .Ok (.Constructor c s fs) →
      ∃ ks, kAs τ dom nm cg (fieldsAt cs ss s tps c) = some ks) :
    ∀ (n : Nat) (y : Value) (T : Ty), sizeOf y < n → Rep cs ss T y → ∀ {k : LK},
      kA τ dom nm cg T = some k → tyOkA D τ τs M T = true →
        HasV D (lowA cs ss cd Kc τ τs M T y) (lowTyA τs M T)
  | 0, _, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, y, T, hsz, hy, k, hkT, hok => by
    have hl : ∀ (ys : List Value) (Ts : List Ty) (ks : List LK), (∀ x ∈ ys, sizeOf x < n) →
        List.Forall₂ (Rep cs ss) Ts ys → kAs τ dom nm cg Ts = some ks → tysOkA D τ τs M Ts = true →
        HasVs D (lowAs cs ss cd Kc τ τs M Ts ys) (lowTysA τs M Ts) := by
      intro ys Ts ks hs h
      induction h generalizing ks with
      | nil => intro _ _; simp only [lowAs, lowTysA, HasVs]
      | @cons T y Ts ys h _ ih =>
        intro h1 h2
        simp only [kAs] at h1
        split at h1 <;> cases h1
        next hk1 hks =>
        simp only [tysOkA, Bool.and_eq_true] at h2
        simp only [lowAs, lowTysA, HasVs]
        exact ⟨lowA_hasV hF hD hk n y T (hs _ (.head _)) h hk1 h2.1,
          ih _ (fun x hx => hs x (.tail _ hx)) hks h2.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := bareTy_spec (cs := cs) (ss := ss) (cd := cd) (Kc := Kc) (τ := τ)
      (τs := τs) (M := M) (dom := dom) (nm := nm) (cg := cg) T
    have h5 : tyOkA D τ τs M (bareTy T) = true := by
      clear h1 h2 h3 h4 hy hkT
      revert hok
      fun_induction bareTy T with
      | case1 _ T _ ih => intro h; exact ih h
      | case2 => exact id
    replace hy := h4 y hy
    rw [← h1] at hkT
    rw [← h3, ← h2]
    have hne := fun x U p => bareTy_ne x U p T
    clear h1 h2 h3 h4 hok
    generalize bareTy T = T at hy hkT hne h5
    have hfr := okA_frag hF h5
    have hok := h5
    cases T with
    | RefinementType x T p => exact absurd rfl (hne x T p)
    | TupleType Ts =>
      obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp hkT
      obtain ⟨ys, rfl, hys⟩ := rep_tuple hy
      simp only [tyOkA, Bool.and_eq_true] at hok
      simp only [lowTyA] at hfr
      simp only [lowA, lowTyA, HasV]
      refine ⟨hfr, hl ys Ts ks (fun x hx => ?_) hys hks hok.1⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega
    | SetType A =>
      obtain ⟨k, hkk, rfl⟩ := Option.map_eq_some_iff.mp hkT
      obtain ⟨A', ys, rfl, hys⟩ := rep_set hy
      have hok : tyOkA D τ τs M A = true := hok
      simp only [lowA, lowTyA, lowAl_eq, HasV]
      refine ⟨erase_frag (okA_frag hF hok), ⟨okA_frag hF hok, .inl (okA_eq hF hok)⟩,
        hasVall_iff.mpr fun z hz => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (dedupTr_sub _ hz)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.SetV.sizeOf_spec] at hsz
      exact lowA_hasV hF hD hk n x A (by omega) (hys x hx) hkk hok
    | MapType A B =>
      simp only [kA] at hkT
      split at hkT <;> cases hkT
      next h1 h2 =>
      obtain ⟨A', B', es, d, rfl, hd, hes⟩ := rep_map hy
      simp only [tyOkA, Bool.and_eq_true] at hok
      obtain ⟨⟨hA, hB⟩, hi⟩ := hok
      simp only [Value.MapV.sizeOf_spec] at hsz
      simp only [lowA, lowTyA, lowAe_eq, HasV]
      refine ⟨erase_frag (okA_frag hF hA), erase_frag (okA_frag hF hB), okA_frag hF hA,
        okA_frag hF hB, ⟨infSort_finite hi, okA_eq hF hA, okA_eq hF hB⟩,
        lowA_hasV hF hD hk n d B (by omega) hd h2 hB, hasEs_iff.mpr fun en hen => ?_⟩
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp (dedupTr_sub _ hen)
      have := List.sizeOf_lt_of_mem hab
      simp only [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨lowA_hasV hF hD hk n a A (by omega) (hes a b hab).1 h1 hA,
        lowA_hasV hF hD hk n b B (by omega) (hes a b hab).2 h2 hB⟩
    | ADTType s tps =>
      simp only [kA] at hkT
      split at hkT <;> cases hkT
      next hd =>
      obtain ⟨c, t, ys, fs, _, _, _, rfl, ht, hc, -, -, hys⟩ := rep_adt hy
      obtain ⟨d, i, fs', hfc, hn, hfs, hfo⟩ := hD s tps hd c fs hc
      obtain ⟨ks, hks⟩ := hk s tps hd c fs hc
      simp only [lowA, lowTyA, HasV]
      refine ⟨trivial, d, i, fs', hfc, hn, hfs ▸ hl ys _ ks (fun x hx => ?_) hys hks hfo⟩
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.ADTV.sizeOf_spec] at hsz
      omega
    | FunctionType As B =>
      obtain ⟨x, hx, hy⟩ := hy
      cases hx
      obtain rfl : y = _ := by simpa only [canonD, or_self] using hy
      simp [lowA, lowTyA, HasV]
    | IntegerType | BooleanType =>
      cases rep_prim hy (fun x h => by cases h; rfl)
      simp [lowA, lowerV, lowTyA, HasV]
    | StringType =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | str h => simpa [lowA, lowerV, lowTyA, HasV] using h
    | RealType =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | real h => simpa [lowA, lowerV, lowTyA, HasV] using h
    | CharType =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | char h =>
        simp only [lowA, lowerV, lowTyA, HasV]
        exact ⟨trivial, trivial, by decide, h⟩
    | RoundingModeType =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | rm m =>
        simp only [lowA, lowerV, lowTyA, HasV]
        exact ⟨trivial, trivial, by decide, by cases m <;> decide, by cases m <;> decide⟩
    | UnitType =>
      cases rep_prim hy (fun x h => by cases h; rfl)
      simp only [lowA, lowerV, lowTyA, HasV]
      exact ⟨⟨trivial, hok⟩, trivial⟩
    | BVType s w =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | bv h => simpa [lowA, lowerV, lowTyA, HasV] using h
    | FPType e s =>
      cases rep_prim hy (fun x h => by cases h; rfl) with
      | fp h hc hf =>
        simp only [tyOkA, decide_eq_true_eq] at hok
        simp only [lowA, lowerV, lowTyA, HasV]
        exact ⟨trivial, trivial, hok, h⟩
    | TypeParameter a =>
      simp only [tyOkA] at hok
      split at hok
      · next c s hc hs =>
        simp only [Bool.and_eq_true] at hok
        cases rep_prim hy (fun x h => by cases h; rfl) with
        | tparam _ i =>
          simp only [lowA, hc, lowTyA, hs]
          exact wrapOk_hasV hok.1.1 i
      · cases hok
    | _ => simp [kA] at hkT

end Main

end Inox.Joined
