/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.KeepsEq

/-!
# The lowering of quotients to representatives keeps the comparisons of values

The values of a quotient are lowered as chosen representatives of their classes (`Codes.rep`).
`RepV rep v w` says that `w` is `v` with every value of a quotient in it replaced by its
representative, those in the representative too. The lowering of `v` is the lowering of `w` as it
would be without quotients (`vr_factor`), so the lowered program compares two values as it compares
these. Where the input finds two values equal exactly when they have the same representatives
(`RepsOk.cmp`), which the laws of the quotients give, the lowering keeps the comparisons of values
of datatypes with quotients in them, of the sets of these, and of the sets of sets
(`keepsEq_reps`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Inox.Quotient (Ev)

variable {O : Oracle}

/-- A value that is neither a construction nor a tuple. -/
def isLeaf : Value → Bool
  | .ADTV _ _ _ | .TupleV _ => false
  | _ => true

mutual
/-- `w` is `v` where the fields of each construction are those that `rep` reads, all the way down. -/
inductive RepV (rep : Id → List Ty → List Value → List Value) : Value → Value → Prop where
  | leaf {v : Value} (h : isLeaf v = true) : RepV rep v v
  | adt {c : Id} {tps : List Ty} {vs ws : List Value} (h : RepVs rep (rep c tps vs) ws) :
      RepV rep (.ADTV c tps vs) (.ADTV c tps ws)
  | tuple {vs ws : List Value} (h : RepVs rep vs ws) : RepV rep (.TupleV vs) (.TupleV ws)
inductive RepVs (rep : Id → List Ty → List Value → List Value) :
    List Value → List Value → Prop where
  | nil : RepVs rep [] []
  | cons {v w : Value} {vs ws : List Value} (h : RepV rep v w) (hs : RepVs rep vs ws) :
      RepVs rep (v :: vs) (w :: ws)
end

section Rep
variable {rep : Id → List Ty → List Value → List Value}

theorem isLeaf_prim {v : Value} (h : IsPrim v = true) : isLeaf v = true := by
  cases v <;> simp_all [IsPrim, isLeaf]

mutual
/-- Where each construction represents itself, each value does. -/
theorem repV_own : ∀ v : Value, RepV (fun _ _ vs => vs) v v
  | .ADTV _ _ vs => .adt (repVs_own vs)
  | .TupleV vs => .tuple (repVs_own vs)
  | .IntV _ | .BoolV _ | .UnitV | .CharV _ | .RealV _ _ | .StringV _ | .BVV _ _ _ | .FPV _ _ _
  | .RoundingModeV _ | .GenericV _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .PropV _ _
  | .ClosureV _ _ _ => .leaf rfl
theorem repVs_own : ∀ vs : List Value, RepVs (fun _ _ vs => vs) vs vs
  | [] => .nil
  | v :: vs => .cons (repV_own v) (repVs_own vs)
end

mutual
theorem repV_det : ∀ {v w w' : Value}, RepV rep v w → RepV rep v w' → w = w'
  | _, _, _, .leaf h, h2 => by cases h2 <;> simp_all [isLeaf]
  | _, _, _, .adt h, h2 => by
    cases h2 with
    | leaf h2 => simp [isLeaf] at h2
    | adt h2 => rw [repVs_det h h2]
  | _, _, _, .tuple h, h2 => by
    cases h2 with
    | leaf h2 => simp [isLeaf] at h2
    | tuple h2 => rw [repVs_det h h2]
theorem repVs_det : ∀ {vs ws ws' : List Value}, RepVs rep vs ws → RepVs rep vs ws' → ws = ws'
  | _, _, _, .nil, h2 => by cases h2; rfl
  | _, _, _, .cons h hs, h2 => by
    cases h2 with
    | cons h' hs' => rw [repV_det h h', repVs_det hs hs']
end

/-! ## Normal forms -/

open Classical in
/-- The normal form of a value that isn't a set: that of the value with its representatives. -/
noncomputable def dataNF (rep : Id → List Ty → List Value → List Value) (v : Value) : Value :=
  if h : ∃ w, RepV rep v w then canonD h.choose else canonD v

theorem dataNF_of {v w : Value} (h : RepV rep v w) : dataNF rep v = canonD w := by
  have h0 : ∃ w, RepV rep v w := ⟨w, h⟩
  rw [dataNF, dite_eq_left h0, repV_det h0.choose_spec h]

theorem dataNF_leaf {v : Value} (h : isLeaf v = true) : dataNF rep v = canonD v :=
  dataNF_of (.leaf h)

open Classical in
mutual
/-- The normal form of a value for the equality of an input with quotients: of the value with its
representatives, and of a set by the normal forms of its elements. -/
noncomputable def repNF (rep : Id → List Ty → List Value → List Value) : Value → Value
  | .SetV _ xs => .SetV .UnitType (sortV (repNFs rep xs).dedup)
  | v => dataNF rep v
noncomputable def repNFs (rep : Id → List Ty → List Value → List Value) : List Value → List Value
  | [] => []
  | x :: xs => repNF rep x :: repNFs rep xs
end

theorem repNFs_eq_map : ∀ xs : List Value, repNFs rep xs = xs.map (repNF rep)
  | [] => by simp [repNFs]
  | x :: xs => by simp [repNFs, repNFs_eq_map xs]

theorem repNF_set {A B : Ty} {xs ys : List Value} :
    repNF rep (.SetV A xs) = repNF rep (.SetV B ys) ↔
      (∀ x ∈ xs, ∃ y ∈ ys, repNF rep y = repNF rep x) ∧
        ∀ y ∈ ys, ∃ x ∈ xs, repNF rep x = repNF rep y := by
  simp only [repNF, Value.SetV.injEq, true_and, sortV_dedup_eq_iff, repNFs_eq_map, List.mem_map]
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · obtain ⟨y, hy, he⟩ := (h (repNF rep x)).mp ⟨x, hx, rfl⟩; exact ⟨y, hy, he⟩
    · obtain ⟨x, hx, he⟩ := (h (repNF rep y)).mpr ⟨y, hy, rfl⟩; exact ⟨x, hx, he⟩
  · rintro ⟨h1, h2⟩ v
    constructor
    · rintro ⟨x, hx, rfl⟩; obtain ⟨y, hy, he⟩ := h1 x hx; exact ⟨y, hy, he⟩
    · rintro ⟨y, hy, rfl⟩; obtain ⟨x, hx, he⟩ := h2 y hy; exact ⟨x, hx, he⟩

theorem repNF_data {v : Value} (h : ∀ A xs, v ≠ .SetV A xs) : repNF rep v = dataNF rep v := by
  cases v <;> first | exact absurd rfl (h _ _) | simp only [repNF]

theorem repNF_prim {w : Value} (h : IsPrim w = true) : repNF rep w = canonD w := by
  rw [repNF_data (by rintro A xs rfl; simp [IsPrim] at h), dataNF_leaf (isLeaf_prim h)]

theorem repNF_prim_inj {v w : Value} (hw : IsPrim w = true) (h : repNF rep v = repNF rep w) :
    v = w := by
  rw [repNF_prim hw] at h
  by_cases hs : ∃ A xs, v = .SetV A xs
  · obtain ⟨A, xs, rfl⟩ := hs
    cases w <;> simp [IsPrim] at hw <;> simp [repNF, canonD] at h
  · rw [repNF_data fun A xs e => hs ⟨A, xs, e⟩] at h
    by_cases hr : ∃ u, RepV rep v u
    · obtain ⟨u, hu⟩ := hr
      rw [dataNF_of hu] at h
      cases canonD_prim_inj hw h
      cases hu with
      | leaf _ => rfl
      | adt _ => simp [IsPrim] at hw
      | tuple _ => simp [IsPrim] at hw
    · rw [dataNF, dite_eq_right hr] at h
      exact canonD_prim_inj hw h

/-- The codes `code` of the function values, where the values of quotients are lowered to the
representatives `rep`. -/
noncomputable def repCodes (code : Int → Option (Value → Prop))
    (rep : Id → List Ty → List Value → List Value) : Codes where
  code := code
  rep := rep
  nf := repNF rep
  nf_prim := repNF_prim_inj

/-! ## The lowering is the one without quotients, of the representatives -/

variable {K : Id → List Ty → Option Id} {C : Codes}

/-- The codes of `C`, where the values of quotients are lowered as they are. -/
noncomputable def Codes.flat (C : Codes) : Codes where
  code := C.code

mutual
theorem vr_factor : ∀ {v v' : Value}, VR K C v v' → ∃ w, RepV C.rep v w ∧ VR K C.flat w v'
  | _, _, .prim h => ⟨_, .leaf (isLeaf_prim h), .prim h⟩
  | _, _, .adt h hs =>
    let ⟨_, h1, h2⟩ := vrs_factor hs
    ⟨_, .adt h1, .adt h h2⟩
  | _, _, .tuple hs =>
    let ⟨_, h1, h2⟩ := vrs_factor hs
    ⟨_, .tuple h1, .tuple h2⟩
  | _, _, .code h hb => ⟨_, .leaf rfl, .code h hb⟩
  | _, _, .prop p p' env env' => ⟨_, .leaf rfl, .prop p p' env env'⟩
  | _, _, .set he hp => ⟨_, .leaf rfl, .set he hp⟩
  | _, _, .map hA hB hp hd => ⟨_, .leaf rfl, .map hA hB hp hd⟩
theorem vrs_factor : ∀ {vs vs' : List Value}, VRs K C vs vs' →
    ∃ ws, RepVs C.rep vs ws ∧ VRs K C.flat ws vs'
  | _, _, .nil => ⟨_, .nil, .nil⟩
  | _, _, .cons h hs =>
    let ⟨_, h1, h2⟩ := vr_factor h
    let ⟨_, h3, h4⟩ := vrs_factor hs
    ⟨_, .cons h1 h3, .cons h2 h4⟩
end

mutual
theorem vr_unfactor : ∀ {v w v' : Value}, RepV C.rep v w → VR K C.flat w v' → VR K C v v'
  | _, _, _, .leaf hl, h2 => by
    cases h2 with
    | prim h => exact .prim h
    | adt _ _ => simp [isLeaf] at hl
    | tuple _ => simp [isLeaf] at hl
    | code h hb => exact .code h hb
    | prop p p' env env' => exact .prop p p' env env'
    | set he hp => exact .set he hp
    | map hA hB hp hd => exact .map hA hB hp hd
  | _, _, _, .adt h, h2 => by
    cases h2 with
    | prim h => simp [IsPrim] at h
    | adt hc hs => exact .adt hc (vrs_unfactor h hs)
  | _, _, _, .tuple h, h2 => by
    cases h2 with
    | prim h => simp [IsPrim] at h
    | tuple hs => exact .tuple (vrs_unfactor h hs)
theorem vrs_unfactor : ∀ {vs ws vs' : List Value}, RepVs C.rep vs ws → VRs K C.flat ws vs' →
    VRs K C vs vs'
  | _, _, _, .nil, h2 => by cases h2; exact .nil
  | _, _, _, .cons h hs, h2 => by
    cases h2 with
    | cons h1 h2 => exact .cons (vr_unfactor h h1) (vrs_unfactor hs h2)
end

end Rep

/-! ## Keeping the comparisons -/

/-- The representatives `rep` of the values of the quotients of `Ps`, in the datatypes of `E`, are
of the kinds of these (`has`), and end (`ex`); and the input finds two values equal exactly when
they have the same representatives (`cmp`). -/
structure RepsOk (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (E : Id → Bool) (rep : Id → List Ty → List Value → List Value) : Prop where
  has : ∀ {c s : Id} {tps : List Ty} {ks : List LK} {vs : List Value}, T c tps = some (s, ks) →
    E s = true → Has T Cd (.data s) (.ADTV c tps vs) → Has T Cd (.tuple ks) (.TupleV (rep c tps vs))
  ex : ∀ {s : Id} {v : Value}, E s = true → Has T Cd (.data s) v → ∃ w, RepV rep v w
  cmp : ∀ {s : Id} {a b x y : Value}, E s = true → Has T Cd (.data s) a → Has T Cd (.data s) b →
    RepV rep a x → RepV rep b y →
      Ev (fun n => O.value_eq Ps n a b) (open Classical in decide (canonD x = canonD y))

section Keep
variable {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {K : Id → List Ty → Option Id} {C : Codes} {E : Id → Bool} {D : Id → List Ty}
  {rep : Id → List Ty → List Value → List Value}

open Classical in
/-- Where the semantics compares the elements of two sets by their normal forms, it compares the
sets so. -/
theorem seteq_nf (hO : O.Sound) {nf : Value → Value} {n : Int} {A B : Ty} {xs ys : List Value}
    (h1 : ∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P n x y = .Ok (decide (nf x = nf y)))
    (h2 : ∀ y ∈ ys, ∀ x ∈ xs, O.value_eq P n y x = .Ok (decide (nf y = nf x))) :
    O.value_eq P n (.SetV A xs) (.SetV B ys) =
      .Ok (decide ((∀ x ∈ xs, ∃ y ∈ ys, nf y = nf x) ∧ ∀ y ∈ ys, ∃ x ∈ xs, nf x = nf y)) := by
  rw [hO.value_eq]
  dsimp only
  rw [subset_canonD hO fun x hx y hy => h2 y hy x hx,
    subset_canonD hO fun y hy x hx => h1 x hx y hy]
  dsimp only
  split
  · next hd =>
    have h := of_decide_eq_true hd
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact ⟨fun hq => ⟨h, hq⟩, fun hq => hq.2⟩
  · next hd =>
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff]
    exact fun hpq => hd (decide_eq_true hpq.1)

theorem dec_congr {p q : Prop} [Decidable p] [Decidable q] {r : Result Bool}
    (h : r = .Ok (decide p)) (e : p ↔ q) : r = .Ok (decide q) := by
  rw [h, decide_eq_decide.mpr e]

mutual
/-- A value with its representatives is of the kind of the value. -/
theorem has_repV (hE : EqOk T E D)
    (hR : ∀ c s tps ks vs, T c tps = some (s, ks) → E s = true → Has T Cd (.data s) (.ADTV c tps vs) →
      Has T Cd (.tuple ks) (.TupleV (rep c tps vs))) :
    ∀ {v w : Value} {k : LK}, RepV rep v w → eqKind E k = true → Has T Cd k v → Has T ⟨Cd.code, fun _ => True⟩ k w
  | _, _, _, .leaf hl, hk, h => by
    cases h with
    | int n => exact .int n
    | bool b => exact .bool b
    | real h => exact .real h
    | str h => exact .str h
    | bv h => exact .bv h
    | data _ _ _ => simp [isLeaf] at hl
    | _ => simp [eqKind] at hk
  | _, _, _, .adt hs, hk, h => by
    have h0 := h
    cases h with
    | data hc _ _ => exact .data hc (has_repVs hE hR hs (hE _ _ _ _ hc hk).1 (hR _ _ _ _ _ hc hk h0)) trivial
    | _ => simp [eqKind] at *
  | _, _, _, .tuple _, hk, h => by
    cases h with
    | _ => simp [eqKind] at *
theorem has_repVs (hE : EqOk T E D)
    (hR : ∀ c s tps ks vs, T c tps = some (s, ks) → E s = true → Has T Cd (.data s) (.ADTV c tps vs) →
      Has T Cd (.tuple ks) (.TupleV (rep c tps vs))) :
    ∀ {vs ws : List Value} {ks : List LK}, RepVs rep vs ws → ks.all (eqKind E) = true →
      Has T Cd (.tuple ks) (.TupleV vs) → Has T ⟨Cd.code, fun _ => True⟩ (.tuple ks) (.TupleV ws)
  | _, _, _, .nil, _, h => by cases h; exact .tupleNil
  | _, _, _, .cons hv hs, hk, h => by
    cases h with
    | tupleCons h1 h2 =>
      simp only [List.all_cons, Bool.and_eq_true] at hk
      exact .tupleCons (has_repV hE hR hv hk.1 h1) (has_repVs hE hR hs hk.2 h2)
end

open Classical in
/-- The lowering of the values of quotients to their representatives keeps the comparisons of
values, where the input finds two values equal when they have the same representatives. -/
theorem keepsEq_reps (hO : O.Sound)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d)
    (hE : EqOk T E D) (hne : ∀ c, sort_equality P c = none) (hR : RepsOk O Ps T Cd E rep)
    {code : Int → Option (Value → Prop)} : KeepsEq O Ps P T Cd K (repCodes code rep) E := by
  have hE0 : EqOk T (fun _ => false) D := fun _ _ _ _ _ h => by cases h
  have key : ∀ {e : EK}, EK.ok (fun _ => false) e = true → e.noSet = true → ∀ {a b : Value},
      Has T Cd e.lk a → Has T Cd e.lk b → ∀ (Q : Program) (n : Int), O.value_eq Q n a b =
        .Ok (open Classical in decide (repNF rep a = repNF rep b)) := by
    intro e hok hn a b ha hb Q n
    have hl : ∀ {v : Value}, Has T Cd e.lk v → repNF rep v = canonD v := by
      intro v hv
      cases e with
      | prim p => exact repNF_prim (ofV_prim (has_pk hv (ek_pk p)))
      | wrap c =>
        cases hv
        rw [repNF_data (by simp), dataNF_leaf rfl]
      | data s => simp [EK.ok] at hok
      | set e => simp [EK.noSet] at hn
    rw [hl ha, hl hb]
    exact ek_veq_canonD hO hE0 (fun _ h => by cases h) hok ha hb
  have hd : ∀ {s : Id} {v w : Value}, Has T Cd (.data s) v → RepV rep v w →
      repNF rep v = canonD w := by
    intro s v w hv hw
    cases hv
    rw [repNF_data (by simp), dataNF_of hw]
  -- the comparisons of values of datatypes in the lowered program
  have hP : ∀ {s : Id} {x y : Value}, E s = true → Has T ⟨Cd.code, fun _ => True⟩ (.data s) x →
      Has T ⟨Cd.code, fun _ => True⟩ (.data s) y → ∀ m, O.value_eq P m x y =
        .Ok (open Classical in decide (canonD x = canonD y)) := fun hs hx hy m =>
    ek_veq_canonD (e := .data _) hO hE (fun _ _ => hne) hs hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro e
    induction e with
    | prim p => exact fun _ ha hb => Inox.Quotient.ev_const fun n => 
        dec_congr (key (e := .prim p) rfl rfl ha hb Ps n) .rfl
    | wrap c => exact fun _ ha hb => Inox.Quotient.ev_const fun n => 
        dec_congr (key (e := .wrap c) rfl rfl ha hb Ps n) .rfl
    | data s =>
      intro a b hs ha hb
      obtain ⟨x, hx⟩ := hR.ex hs ha
      obtain ⟨y, hy⟩ := hR.ex hs hb
      obtain ⟨N, h⟩ := hR.cmp hs ha hb hx hy
      exact ⟨N, fun n hn => dec_congr (h n hn) (by rw [← hd ha hx, ← hd hb hy]; exact .rfl)⟩
    | set e ih =>
      intro a b hok ha hb
      cases ha with
      | @mset _ A xs h1 _ _ =>
      cases hb with
      | @mset _ B ys h2 _ _ =>
      obtain ⟨N, hN⟩ := from_all (L := xs) (p := fun x n => ∀ y ∈ ys,
          O.value_eq Ps n x y = .Ok (decide (repNF rep x = repNF rep y)) ∧
          O.value_eq Ps n y x = .Ok (decide (repNF rep y = repNF rep x))) fun x hx =>
        from_all fun y hy => by
          obtain ⟨N1, h3⟩ := ih hok (h1 x hx) (h2 y hy)
          obtain ⟨N2, h4⟩ := ih hok (h2 y hy) (h1 x hx)
          exact ⟨max N1 N2, fun n hn => ⟨h3 n (by omega), h4 n (by omega)⟩⟩
      refine ⟨N, fun n hn => ?_⟩
      have := seteq_nf (A := A) (B := B) hO (nf := repNF rep) (fun x hx y hy => (hN n hn x hx y hy).1)
        (fun y hy x hx => (hN n hn x hx y hy).2)
      exact dec_congr this (repNF_set (A := A) (B := B)).symm
  · intro e
    induction e with
    | prim p =>
      rintro a a' b b' _ ⟨ha, -, rfl⟩ ⟨hb, -, rfl⟩ m
      exact dec_congr (key (e := .prim p) rfl rfl ha hb P m) .rfl
    | wrap c =>
      rintro a a' b b' _ ⟨ha, i, tpa, rfl, rfl⟩ ⟨hb, j, tpb, rfl, rfl⟩ m
      have h0 := vh_eq_at (C := (repCodes code rep).flat) (K := K) (fuel := m) (Ps := P) hO hK hE0 (fun _ h => by cases h) hne
        (fun _ _ _ => rfl) (e := .wrap c) rfl (Cd := Cd) ⟨ha, i, tpa, rfl, rfl⟩ ⟨hb, j, tpb, rfl, rfl⟩
      obtain ⟨r, h1, h2⟩ := h0
      rw [key (e := .wrap c) rfl rfl ha hb P m] at h1
      cases h1
      rw [h2]
      congr 1
    | data s =>
      rintro a a' b b' hs ⟨ha, ra⟩ ⟨hb, rb⟩ m
      obtain ⟨x, hx, rx⟩ := vr_factor ra
      obtain ⟨y, hy, ry⟩ := vr_factor rb
      have hx' := has_repV hE (fun _ _ _ _ _ => hR.has) hx (k := .data s) hs ha
      have hy' := has_repV hE (fun _ _ _ _ _ => hR.has) hy (k := .data s) hs hb
      obtain ⟨r, h1, h2⟩ := vh_eq_at (fuel := m) (Ps := P) hO hK hE (fun _ _ => hne) hne
        (fun _ _ _ => rfl) (e := .data s) hs ⟨hx', rx⟩ ⟨hy', ry⟩
      rw [hP hs hx' hy'] at h1
      cases h1
      rw [h2]
      congr 1
      exact decide_eq_decide.mpr (by rw [← hd ha hx, ← hd hb hy]; exact Iff.rfl)
    | set e ih =>
      rintro a a' b b' hok ⟨ha, ra⟩ ⟨hb, rb⟩ m
      cases ha with
      | @mset _ A xs h1 _ _ =>
      cases hb with
      | @mset _ B ys h2 _ _ =>
      cases a' <;> simp only [VE] at ra
      next A' xs' =>
      cases b' <;> simp only [VE] at rb
      next B' ys' =>
      -- the elements of the lowered sets, compared by the normal forms of elements of the sets
      have hq : ∀ {us us' vs vs' : List Value}, (∀ x ∈ us, Has T Cd e.lk x) →
          (∀ x ∈ vs, Has T Cd e.lk x) → Pm (VE K (repCodes code rep) e) us us' →
          Pm (VE K (repCodes code rep) e) vs vs' →
          O.subset P m us' vs' = .Ok (decide (∀ x ∈ us, ∃ y ∈ vs, repNF rep y = repNF rep x)) := by
        intro us us' vs vs' h1 h2 r1 r2
        have hq : EqOnF O P m P m fun (a a' : Value) => a = a' ∧ (a ∈ us' ∨ a ∈ vs') := by
          rintro a _ b _ ⟨rfl, ha⟩ ⟨rfl, hb⟩
          have hh : ∀ z, z ∈ us' ∨ z ∈ vs' → ∃ x, VH T Cd K (repCodes code rep) e x z := by
            rintro z (hz | hz)
            · obtain ⟨x, hx, r⟩ := r1.2 z hz; exact ⟨x, h1 x hx, r⟩
            · obtain ⟨x, hx, r⟩ := r2.2 z hz; exact ⟨x, h2 x hx, r⟩
          obtain ⟨x, hx⟩ := hh a ha
          obtain ⟨y, hy⟩ := hh b hb
          exact ⟨_, ih hok hx hy m, ih hok hx hy m⟩
        -- a normal form of the elements of the lowered sets
        let nf' : Value → Value := fun z => if h : ∃ x, VH T Cd K (repCodes code rep) e x z then
          repNF rep h.choose else z
        have hnf : ∀ {x z}, VH T Cd K (repCodes code rep) e x z → nf' z = repNF rep x := by
          intro x z h
          have h0 : ∃ x, VH T Cd K (repCodes code rep) e x z := ⟨x, h⟩
          simp only [nf']
          rw [dite_eq_left h0]
          have e1 := ih hok h0.choose_spec h m
          have e2 := ih hok h h m
          rw [e2] at e1
          simp only [Result.Ok.injEq, decide_true] at e1
          exact of_decide_eq_true e1.symm
        rw [subset_canonD (nf := nf') hO fun x' hx' y' hy' => by
          obtain ⟨x, hx, r⟩ := r1.2 x' hx'
          obtain ⟨y, hy, r'⟩ := r2.2 y' hy'
          rw [hnf (z := x') ⟨h1 x hx, r⟩, hnf (z := y') ⟨h2 y hy, r'⟩]
          exact dec_congr (ih hok ⟨h2 y hy, r'⟩ ⟨h1 x hx, r⟩ m) .rfl]
        congr 1
        refine decide_eq_decide.mpr ⟨fun h x hx => ?_, fun h x' hx' => ?_⟩
        · obtain ⟨x', hx', r⟩ := r1.1 x hx
          obtain ⟨y', hy', e0⟩ := h x' hx'
          obtain ⟨y, hy, r'⟩ := r2.2 y' hy'
          rw [hnf (z := x') ⟨h1 x hx, r⟩, hnf (z := y') ⟨h2 y hy, r'⟩] at e0
          exact ⟨y, hy, e0⟩
        · obtain ⟨x, hx, r⟩ := r1.2 x' hx'
          obtain ⟨y, hy, e0⟩ := h x hx
          obtain ⟨y', hy', r'⟩ := r2.1 y hy
          exact ⟨y', hy', by rw [hnf (z := x') ⟨h1 x hx, r⟩, hnf (z := y') ⟨h2 y hy, r'⟩]; exact e0⟩
      rw [hO.value_eq]
      dsimp only
      rw [hq h1 h2 ra rb, hq h2 h1 rb ra]
      dsimp only
      have hs := repNF_set (rep := rep) (A := A) (B := B) (xs := xs) (ys := ys)
      split
      · next hd =>
        congr 1
        exact decide_eq_decide.mpr ⟨fun h => hs.mpr ⟨of_decide_eq_true hd, h⟩, fun h => (hs.mp h).2⟩
      · next hd =>
        congr 1
        exact (decide_eq_false fun h => hd (decide_eq_true (hs.mp h).1)).symm
  · intro e
    induction e with
    | prim p =>
      rintro x y y' _ hx he ⟨hy, hpy, rfl⟩
      have hpx := has_pk hx (ek_pk p)
      cases repNF_prim_inj (ofV_prim hpy) he
      exact ⟨hx, hpx, rfl⟩
    | wrap c =>
      rintro x y y' _ hx he ⟨hy, i, tps, rfl, rfl⟩
      cases hx with
      | wrap j =>
      cases repNF_prim_inj (w := .GenericV c.1 i) rfl he
      exact ⟨.wrap i, i, tps, rfl, rfl⟩
    | data s =>
      rintro x y y' hs hx he ⟨hy, ry⟩
      obtain ⟨v, hv, rv⟩ := vr_factor ry
      obtain ⟨u, hu⟩ := hR.ex hs hx
      have hu' := has_repV hE (fun _ _ _ _ _ => hR.has) hu (k := .data s) hs hx
      have hv' := has_repV hE (fun _ _ _ _ _ => hR.has) hv (k := .data s) hs hy
      have he' : canonD u = canonD v := (hd hx hu).symm.trans (he.trans (hd hy hv))
      have := vh_close_at (fuel := 0) (Ps := P) (K := K) hO hE (fun _ _ => hne) (fun _ _ _ => rfl)
        (e := .data s) hs hu' (.inl (by rw [hP hs hu' hv', he']; simp)) ⟨hv', rv⟩
      exact ⟨hx, vr_unfactor hu this.2⟩
    | set e ih =>
      rintro x y y' hok hx he ⟨hy, ry⟩
      refine ⟨hx, ?_⟩
      cases hx with
      | @mset _ A xs h1 _ _ =>
      cases hy with
      | @mset _ B ys h2 _ _ =>
      cases y' <;> simp only [VE] at ry
      next B' ys' =>
      obtain ⟨g1, g2⟩ := (repNF_set (A := A) (B := B)).mp he
      refine ⟨fun x hx => ?_, fun z' hz' => ?_⟩
      · obtain ⟨y, hy, e0⟩ := g1 x hx
        obtain ⟨y', hy', r⟩ := ry.1 y hy
        exact ⟨y', hy', (ih hok (h1 x hx) e0.symm ⟨h2 y hy, r⟩).2⟩
      · obtain ⟨y, hy, r⟩ := ry.2 z' hz'
        obtain ⟨x, hx, e0⟩ := g2 y hy
        exact ⟨x, hx, (ih hok (h1 x hx) e0 ⟨h2 y hy, r⟩).2⟩

end Keep

end Inox.Lowered
