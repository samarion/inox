/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.InputGraph
import Inox.Joined.QuotAbs
import Inox.Joined.QuotCall
import Inox.Certify.ClassOk

/-!
# What the graph of a link says of the quotients of the query

The values of the datatypes of the query that hold no quotient are the lowerings of the values of the
input of the same shape (`up_ex`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE ctorSort)

/-- Each constructor of the datatypes of `W` is that of a constructor of the kinds, at the type
arguments of the datatype. -/
def CtorsUp (D : List Data) (K : CMap) (W : Id → Bool) (T : Id → List Ty) (nm : Id → Id) : Prop :=
  ∀ s c' d i fs, W s = true → findCtor D c' = some (d, i, fs) → d.name = nm s →
    ∃ c ks, K c (T s) = some c' ∧ K.kinds c (T s) = some (s, ks)

/-- The numerator and the denominator of a rational number are those of a value of the reals. -/
theorem canon_of_rat (q : ℚ) :
    0 < (q.den : Int) ∧ Inox.Semantics.gcd (Inox.Semantics.abs q.num) q.den = 1 := by
  refine ⟨by exact_mod_cast q.den_pos, ?_⟩
  have h : Inox.Semantics.abs q.num = (q.num.natAbs : Int) := by
    unfold Inox.Semantics.abs; split <;> omega
  rw [h, gcd_nat]
  exact_mod_cast q.reduced

section
variable [FunTyping] {O : Oracle} {Ps : Program} {K : CMap} {Cd : Vals} {C : Codes} {CT : DCodes}
  {D : List Data} {E W : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id}

/-- A value of a type of the query whose datatypes are of `W`, which have no quotient, is the lowering
of a value of the kind of that type. -/
theorem up_ex (hK : KindTys Ps K.kinds E T σ) (hD : KindData D K E nm)
    (hsort : ∀ {c s : Id} {tps : List Ty} {ks : List LK}, K.kinds c tps = some (s, ks) →
      ctorSort Ps c = some (σ s))
    (hUp : CtorsUp D K W T nm) (hWE : ∀ s, W s = true → E s = true)
    (hW : ∀ c θ s ks, K.kinds c θ = some (s, ks) → W s = true → ks.all (repKind W) = true)
    (hrep : ∀ c θ s ks vs, K.kinds c θ = some (s, ks) → W s = true → C.rep c θ vs = vs)
    (hd : ∀ v, TypedData O Ps K.kinds E v → Cd.data v)
    (hty : ∀ c s ks vs, K.kinds c (T s) = some (s, ks) → W s = true → vs.length = ks.length →
      (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) →
        ∃ env args, O.has_type Ps env (.ADTV c (T s) vs) (.ADTType (σ s) args) = true) :
    ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → repKind W k = true →
        HasV D v' (kindLowTy nm k) → ∃ v, HasE O Ps (Inox.Lowered.kindTy σ T k) v ∧ Has K.kinds Cd k v ∧
          Own.VK K C k v v' CT ∧ RepV C.rep v v) ∧
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (repKind W) = true →
        HasVs D vs' (ks.map (kindLowTy nm)) → ∃ vs, vs.length = ks.length ∧
          (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) ∧
          Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ Own.VKs K C ks vs vs' CT ∧ RepVs C.rep vs vs := by
  have hlist : ∀ n : Nat, (∀ (k : LK) (v' : Value), sizeOf v' < n → repKind W k = true →
        HasV D v' (kindLowTy nm k) → ∃ v, HasE O Ps (Inox.Lowered.kindTy σ T k) v ∧ Has K.kinds Cd k v ∧
          Own.VK K C k v v' CT ∧ RepV C.rep v v) →
      ∀ (ks : List LK) (vs' : List Value), (∀ v' ∈ vs', sizeOf v' < n) → ks.all (repKind W) = true →
        HasVs D vs' (ks.map (kindLowTy nm)) → ∃ vs, vs.length = ks.length ∧
          (∀ p ∈ vs.zip (ks.map (Inox.Lowered.kindTy σ T)), HasE O Ps p.2 p.1) ∧
          Has K.kinds Cd (.tuple ks) (.TupleV vs) ∧ Own.VKs K C ks vs vs' CT ∧ RepVs C.rep vs vs := by
    intro n h1 ks
    induction ks with
    | nil =>
      intro vs' _ _ h
      cases vs' with
      | nil => exact ⟨[], rfl, by simp, .tupleNil, trivial, .nil⟩
      | cons => simp [HasVs] at h
    | cons k ks ih =>
      intro vs' hn hk h
      cases vs' with
      | nil => simp [HasVs] at h
      | cons v' vs' =>
      simp only [List.map_cons, HasVs] at h
      simp only [List.all_cons, Bool.and_eq_true] at hk
      obtain ⟨v, a1, a2, a3, a4⟩ := h1 k v' (hn _ (.head _)) hk.1 h.1
      obtain ⟨vs, b0, b1, b2, b3, b4⟩ := ih vs' (fun w hw => hn w (.tail _ hw)) hk.2 h.2
      refine ⟨v :: vs, by simp [b0], ?_, .tupleCons a2 b2, ⟨a3, b3⟩, .cons a4 b4⟩
      intro p hp
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact a1
      · exact b1 p hp
  intro n
  induction n with
  | zero => exact ⟨fun _ _ h => absurd h (Nat.not_lt_zero _),
      hlist 0 fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    refine (fun h => ⟨h, hlist _ h⟩) fun k v' hn hk h => ?_
    cases k <;> simp only [repKind, Bool.false_eq_true] at hk <;> simp only [kindLowTy] at h
    case int =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim rfl, .int _, ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl⟩
    case bool =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim rfl, .bool _, ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl⟩
    case str =>
      cases v' <;> simp only [HasV] at h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type] using valid_chars_of h), .str h, ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl⟩
    case real =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨q, rfl, rfl⟩ := h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type] using canon_of_rat q), .real (canon_of_rat q),
        ⟨⟨_, _, rfl⟩, rfl⟩, .leaf rfl⟩
    case bv s w =>
      cases v' <;> simp only [HasV] at h
      obtain ⟨rfl, rfl, h⟩ := h
      exact ⟨_, .prim (by simpa [Inox.Lowered.kindTy, prim_has_type, pow2_eq (Int.le_of_lt h.1)] using h.2), .bv h, ⟨⟨_, rfl⟩, rfl⟩, .leaf rfl⟩
    case tuple ks =>
      cases v' <;> simp only [HasV] at h
      next vs' =>
      rw [kindLowTys_map] at h
      obtain ⟨vs, b0, b1, b2, b3, b4⟩ := ih.2 ks vs' (fun w hw => Nat.lt_of_lt_of_le
        (Inox.Quotient.size_tuple hw) (Nat.le_of_lt_succ hn)) (repKind_tuple.symm.trans hk) h.2
      exact ⟨.TupleV vs, .tuple (by simpa [kindTys_map] using b0) (kindTys_map (σ := σ) (D := T) ks ▸ b1),
        b2, b3, .tuple b4⟩
    case data s =>
      cases v' <;> simp only [HasV] at h
      next c' tps vs' =>
      obtain ⟨rfl, d, i, fs, hf, hds, hvs⟩ := h
      obtain ⟨c, ks, hc, hks⟩ := hUp s c' d i fs hk hf hds
      obtain ⟨-, d2, i2, fs2, hf2, -, hfs⟩ := hD c _ s ks c' hks (hWE s hk) hc
      rw [hf] at hf2
      cases hf2
      rw [hfs] at hvs
      obtain ⟨vs, b0, b1, b2, b3, b4⟩ := ih.2 ks vs' (fun w hw => by
        have := List.sizeOf_lt_of_mem hw
        simp at hn
        omega) (hW _ _ _ _ hks hk) hvs
      obtain ⟨env, args, ht⟩ := hty c s ks vs hks hk b0 b1
      refine ⟨.ADTV c (T s) vs, .adt (hsort hks) (hK.fields hks (hWE s hk)) (by simpa using b0) b1 ⟨env, args, ht⟩,
        .data hks b2 (hd _ ?_), Own.vk_data.mpr (.mk hc hks (Own.vks_rels.mp b3)),
        .adt (by rw [hrep _ _ _ _ _ hks hk]; exact b4)⟩
      rintro c1 tps1 vs1 s1 ks1 e h1 -
      cases e
      cases hks.symm.trans h1
      exact ⟨_, env, args, hsort hks, ht⟩

end

/-! ## The classes of the constructions -/

section
variable [FunTyping]

mutual
/-- The constructions in the values of the types of the query have no type arguments. -/
theorem noTps_of_hasV {D : List Data} : ∀ (v : Value) (T : Ty), HasV D v T → noTps v = true
  | .ADTV _ tps vs, T, h => by
    cases T with
    | ADTType s args =>
      cases args with
      | cons => simp [HasV] at h
      | nil =>
        simp only [HasV] at h
        obtain ⟨rfl, _, _, fs, -, -, h⟩ := h
        simp only [noTps, List.isEmpty_nil, Bool.true_and]
        exact noTpss_of_hasVs vs _ h
    | _ => simp [HasV] at h
  | .TupleV vs, T, h => by
    cases T with
    | TupleType Ts =>
      simp only [HasV] at h
      exact noTpss_of_hasVs vs _ h.2
    | _ => simp [HasV] at h
  | .IntV _, _, _ | .BoolV _, _, _ | .UnitV, _, _ | .CharV _, _, _ | .RealV _ _, _, _
  | .StringV _, _, _ | .BVV _ _ _, _, _ | .FPV _ _ _, _, _ | .RoundingModeV _, _, _
  | .SetV _ _, _, _ | .BagV _ _, _, _ | .MapV _ _ _ _, _, _ | .ClosureV _ _ _, _, _
  | .GenericV _ _, _, _ | .PropV _ _, _, _ => by simp only [noTps]
/-- `noTps_of_hasV` of each value. -/
theorem noTpss_of_hasVs {D : List Data} : ∀ (vs : List Value) (Ts : List Ty), HasVs D vs Ts →
    noTpss vs = true
  | [], _, _ => rfl
  | _ :: _, [], h => by simp [HasVs] at h
  | v :: vs, T :: Ts, h => by
    simp only [HasVs] at h
    simp only [noTpss, noTps_of_hasV v T h.1, noTpss_of_hasVs vs Ts h.2, Bool.and_self]
end

/-- Values of a plain type of the query with the same normal form are the same. -/
theorem eq_of_canonD_plain {D : List Data} (hDO : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) {T : Ty} (hT : plainQField S T = true) {v w : Value}
    (hv : HasV D v T) (hw : HasV D w T) (h : canonD v = canonD w) : v = w :=
  trV_inj_plain hDO hS _ _ _ hT hv hw ((trV_canonD hDO hv hw (foV_qArg hDO (foData_of_plain hS) _ _ (qArg_plain hT) hv)
    (foV_qArg hDO (foData_of_plain hS) _ _ (qArg_plain hT) hw)).mpr h)

end

section
open Inox.Quotient (Veq Shape Laws least)
variable [FunTyping] {O : Oracle} {Ps P : Program} {Cd : Vals} {K : CMap} {C : Codes} {CT : DCodes}
  {E E' E'' : Id → Bool} {T : Id → List Ty} {σ nm : Id → Id} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop} {D : List Data} {S : List Id}

/-- What `classOk_of` and `own_class` need of the lowering of the quotients: what `abs_chosen` does,
and that the datatypes of the kinds of `E` are ones of the query. -/
structure ClassHyps (O : Oracle) (Ps P : Program) (Cd : Vals) (K : CMap) (C : Codes) (CT : DCodes)
    (E E' E'' : Id → Bool) (T : Id → List Ty) (σ nm : Id → Id) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (D : List Data) (S : List Id) : Prop where
  sound : O.Sound
  kinds : QuotKinds Ps K.kinds E T σ
  reps : RepKinds O Ps K.kinds Cd E T σ F Rep
  laws : Laws O Ps Rep
  ctors : ∀ c tps s ks, K.kinds c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c'
  rep : C.rep = chosenRep O Ps F Rep
  ok : RepsOk O Ps P K.kinds Cd E' C.rep
  sub : ∀ s, E s = true → E'' s = true
  keeps : KeepsEq O Ps P K.kinds Cd K C CT E' E''
  congr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
    Veq O Ps x y true → ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true)
  data : KindData D K E nm
  dataOk : DataOk D
  plain : S.all (plainData D S) = true

variable (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S)
include H

/-- What a value of the kind of a quotient is lowered to is of the datatype, and the class function
gives it for itself. -/
theorem own_class {c s f : Id} {tps : List Ty} {k : LK} {c' : Id} (hf : sort_equality Ps c = some f)
    (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some c')
    (hp : plainQField S (.ADTType (nm s) []) = true) {x w' : Value}
    (hx : Has K.kinds Cd (.data s) (.ADTV c tps [x])) (h : VK K C (.data s) (.ADTV c tps [x]) w' CT)
    (hn : noTps w' = true) :
    HasV D w' (.ADTType (nm s) []) ∧ absBy K Cd C CT c tps s k [w'] = .Ok w' := by
  have hs := H.kinds.quot hf hc
  have hB : BaseOk K.kinds E T := H.kinds.eqOk
  have hT : ∀ {v w}, Has K.kinds Cd (.data s) v → VK K C (.data s) v w CT → noTps w = true →
      HasV D w (.ADTType (nm s) []) := fun h1 h2 h3 =>
    hasV_of_low (k := .data s) hB H.data H.dataOk H.ok h1 hs nofun h2 h3
  obtain ⟨y, e1, e2, e3, -⟩ := chosen_spec H.sound H.kinds H.reps H.laws hs hf hx
  obtain ⟨c1, tps1, vs, c2, tps2, tps0, ks, vs', e, rfl, k1, k2, hvs⟩ := vk_data_inv h
  cases e
  obtain rfl : tps0 = tps := (hB _ _ _ _ k2 hs).2.symm.trans (hB _ _ _ _ hc hs).2
  rw [hc] at k2; cases k2
  rw [hc'] at k1; cases k1
  rw [H.rep, e2] at hvs
  match vs', hvs with
  | [y'], hvs =>
  have hy := e3
  cases hy with
  | data h1 h2 h3 =>
  rw [hc] at h1; cases h1
  cases h2 with
  | tupleCons h2 _ =>
  obtain ⟨w'', a1, a2⟩ := abs_chosen H.sound H.kinds H.reps H.laws H.ctors H.rep H.ok H.sub H.keeps
    H.congr hf hc h2 h3 hvs.1
  have a1 := a1 _ tps2 hc'
  have hn' := (absBy_some a1).1
  refine ⟨hT hx h hn, ?_⟩
  have hv : Veq O Ps (.ADTV c tps0 [x]) (.ADTV c tps0 [y]) true := by
    obtain ⟨_, _, -, -, h3, -⟩ := Inox.Quotient.least_spec H.sound H.laws (H.reps.hasS (k := .data s) hs hx)
    rwa [e1] at h3
  obtain ⟨M, hM⟩ := hv
  have e4 := (H.keeps.el (repKind_clK (k := .data s) H.sub hs)).eq ⟨hx, h⟩ ⟨e3, a2⟩ (hM M (Int.le_refl _))
  have := eq_of_canonD_plain H.dataOk H.plain hp (hT hx h hn) (hT e3 a2 hn')
    (by simpa using e4)
  rw [a1, ← this]

/-- **The class functions of the graph are those of the equivalences** (`ClassOk`): the graph `G`
answers the class function `q.g` of the quotient of the constructor `c` at `tps` with the lowerings of
the classes, each value of the representation in the query is one that the input has (`hup`), and the
equivalence of the query gives what that of the input does (`hcall`). -/
theorem classOk_of {G : Graph} {q : Inox.Certify.ClassSig} {c s f : Id} {tps : List Ty} {k : LK}
    (hf : sort_equality Ps c = some f) (hc : K.kinds c tps = some (s, [k])) (hc' : K c tps = some q.c)
    (hp : plainQField S (.ADTType (nm s) []) = true)
    (hd : q.d = nm s) (hG : G q.g = some (absBy K Cd C CT c tps s k))
    (hone : ∀ c' d i fs, findCtor D c' = some (d, i, fs) → d.name = nm s → c' = q.c)
    (hup : ∀ x', HasV D x' (kindLowTy nm k) →
      ∃ x, Has K.kinds Cd k x ∧ Cd.data (.ADTV c tps [x]) ∧ VK K C k x x' CT)
    (hcall : ∀ x y x' y' b n, Has K.kinds Cd k x → Has K.kinds Cd k y → VK K C k x x' CT →
      VK K C k y y' CT → call O Ps false n f tps [] [x, y] = .Ok (.BoolV b) →
      ∃ n, fcall G O P n q.f [] [] [x', y'] = .Ok (.BoolV b)) :
    Inox.Certify.ClassOk G O P D q := by
  have hs := H.kinds.quot hf hc
  obtain ⟨-, d, i, fs, h1, h2, h3⟩ := H.data _ _ _ _ _ hc hs hc'
  have hgo : ∀ {v w}, Inox.Certify.ClassOf G O P q v w ↔ absBy K Cd C CT c tps s k [v] = .Ok w := by
    intro v w
    constructor
    · rintro ⟨n, hn⟩
      by_cases h0 : n ≤ 0
      · rw [fcallA, dite_eq_left h0] at hn; cases hn
      · rwa [fcall_graph hG h0] at hn
    · exact fun h => ⟨1, by rw [fcall_graph hG (by decide)]; exact h⟩
  have hsh : ∀ v, HasV D v (.ADTType q.d []) → ∃ x', v = .ADTV q.c [] [x'] ∧
      HasV D x' (kindLowTy nm k) := by
    intro v hv
    cases v <;> simp only [HasV] at hv
    obtain ⟨rfl, d1, i1, fs1, g1, g2, g3⟩ := hv
    cases hone _ _ _ _ g1 (g2.trans hd)
    rw [h1] at g1; cases g1
    rw [h3] at g3
    revert g3
    rename_i vs
    intro g3
    match vs, g3 with
    | [x'], g3 => exact ⟨x', rfl, g3.1⟩
    | [], g3 => exact g3.elim
    | _ :: _ :: _, g3 => exact g3.2.elim
  have hdat : ∀ {y : Value}, Has K.kinds Cd k y → Cd.data (.ADTV c tps [y]) →
      Has K.kinds Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  have habs : ∀ {x x'}, Has K.kinds Cd k x → Cd.data (.ADTV c tps [x]) → VK K C k x x' CT →
      ∃ w', absBy K Cd C CT c tps s k [.ADTV q.c [] [x']] = .Ok w' ∧ noTps w' = true ∧
        VK K C (.data s) (.ADTV c tps [x]) w' CT := by
    intro x x' hx hdx hv
    obtain ⟨w', a1, a2⟩ := abs_chosen H.sound H.kinds H.reps H.laws H.ctors H.rep H.ok H.sub H.keeps
      H.congr hf hc hx hdx hv
    exact ⟨w', a1 _ [] hc', (absBy_some (a1 _ [] hc')).1, a2⟩
  refine ⟨fun v hv => (hsh v hv).imp fun _ h => h.1, fun v hv => ?_, fun x' y' v w hx hy hv hw => ?_⟩
  · obtain ⟨x', rfl, hx'⟩ := hsh v hv
    obtain ⟨x, hx, hdx, hvx⟩ := hup x' hx'
    obtain ⟨w', a1, a2, a3⟩ := habs hx hdx hvx
    obtain ⟨b1, b2⟩ := own_class H hf hc hc' hp (hdat hx hdx) a3 a2
    exact ⟨w', hgo.mpr a1, hd ▸ b1, hgo.mpr b2⟩
  · obtain ⟨_, e, hx'⟩ := hsh _ hx
    cases e
    obtain ⟨_, e, hy'⟩ := hsh _ hy
    cases e
    obtain ⟨x, hx, hdx, hvx⟩ := hup x' hx'
    obtain ⟨y, hy, hdy, hvy⟩ := hup y' hy'
    obtain ⟨v', a1, a2, a3⟩ := habs hx hdx hvx
    obtain ⟨w', b1, b2, b3⟩ := habs hy hdy hvy
    rw [hgo, a1] at hv; cases hv
    rw [hgo, b1] at hw; cases hw
    obtain ⟨n, b, hb⟩ := H.laws.total c f tps x y hf (H.reps.rep H.kinds hf hc (hdat hx hdx))
      (H.reps.rep H.kinds hf hc (hdat hy hdy))
    obtain ⟨m, hm⟩ := hcall x y x' y' b n hx hy hvx hvy hb
    refine ⟨m, b, hm, ?_⟩
    have e4 := (H.keeps.el (repKind_clK (k := .data s) H.sub hs)).eq ⟨hdat hx hdx, a3⟩ ⟨hdat hy hdy, b3⟩
      (Inox.Quotient.ve_adt_quot H.sound.toSoundRest hf hb)
    refine ⟨fun h => ?_, fun h => by rw [e4, h]; simp⟩
    rw [h] at e4
    exact eq_of_canonD_plain H.dataOk H.plain hp
      (own_class H hf hc hc' hp (hdat hx hdx) a3 a2).1 (own_class H hf hc hc' hp (hdat hy hdy) b3 b2).1
      (by simpa using e4)

end

end Inox.Joined
