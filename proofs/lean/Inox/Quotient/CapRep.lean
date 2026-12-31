/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Quotient.RespRep
import all Inox.Semantics

@[expose] public section


/-!
# One member of each class of captured values

Closures of one lambda over two members of a class of a quotient, or over sets and bags of such members, are
different values, though programs that respect the equivalences can't tell them apart. The query has one code
for them. `capRep` chooses one member of the class of a value, of the types that the value has, and
`mapCaps` replaces the values that a closure captures: closures over values of one class (`SameCap`) are
replaced by one closure (`capRep_eq`).

The classes are those of `Veq`, among the values of the same shapes (`Good`) for the representations that
`value_eq` compares, of the same erased types, and, as representations of quotients, of one class of each
equivalence.
-/

namespace Inox.Quotient
open Inox.Semantics Inox.Bridge

/-- The equivalence holds of equivalent representations alike. -/
theorem eqvH_ev {O : Oracle} {P : Program} (hR : O.Respects)
    (hqa : Respecting QEquiv.SQ O.answer) {f : Id} {tps : List Ty} {x x' y : Value} (hx : equiv_value x x' = true)
    (h : EqvH O P f tps x y) : EqvH O P f tps x' y := by
  have hv : Equivalent.EVs [x, y] [x', y] := by
    change equiv_values _ _ = true
    simp only [Equivalent.values_cons, hx, Equivalent.eqv_refl, Bool.true_and]
    simp
  rcases h with ⟨n, hn⟩ | h
  · have hc := (Equivalent.eqr_iff _ _).1
      (Equivalent.call_respects (P := P) (gd := false) hR n f tps [] hv)
    obtain ⟨w, hw, he⟩ := hc.ok hn
    have := (Equivalent.eqv_iff _ _).1 he
    simp only [Equivalent.Inv] at this
    subst this
    exact .inl ⟨n, hw⟩
  · exact .inr ((QEquiv.prop_call_iff hR hqa hv).1 h)

/-- The values `v` and `w` have the same shapes and the same erased types, the program finds them equal, and
they are representations of the same values of quotients. -/
def SameCap (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (v w : Value) : Prop :=
  (∀ S, Good O P F (BoolRep O P Rep) S v ↔ Good O P F (BoolRep O P Rep) S w) ∧
    (∀ S, Good O P F (BoolRep O P Rep) S v → Veq O P v w true) ∧
      (∀ T, erase T = T → O.has_type P (.Env [] []) v T = O.has_type P (.Env [] []) w T) ∧
        ∀ c f θ, sort_equality P c = some f →
          (Rep f θ v ↔ Rep f θ w) ∧ (Rep f θ v → EqvH O P f θ v w)

/-- A member of the class of `v` by `SameCap`: the same one for all its members (`capRep_eq`). -/
noncomputable def capRep (O : Oracle) (P : Program) (F : Id → List Ty → Option (List Shape))
    (Rep : Id → List Ty → Value → Prop) (v : Value) : Value :=
  Classical.epsilon (SameCap O P F Rep v)

section
variable {O : Oracle} {P : Program} {F : Id → List Ty → Option (List Shape)}
  {Rep : Id → List Ty → Value → Prop}

section
variable (hO : O.Sound) (hL : GLaws O P Rep)
include hO hL

theorem sameCap_refl (v : Value) : SameCap O P F Rep v v :=
  ⟨fun _ => .rfl, fun _ h => veq_refl hO hL.bool h.1, fun _ _ => rfl,
    fun c f θ hc => ⟨.rfl, hL.refl c f θ v hc⟩⟩

theorem sameCap_symm {v w : Value} (h : SameCap O P F Rep v w) : SameCap O P F Rep w v :=
  ⟨fun S => (h.1 S).symm, fun S hw => veq_symm hO hL.bool ((h.1 S).2 hw).1 hw.1 (h.2.1 S ((h.1 S).2 hw)),
    fun T hT => (h.2.2.1 T hT).symm, fun c f θ hc =>
      have h' := h.2.2.2 c f θ hc
      ⟨h'.1.symm, fun hw => hL.symm c f θ v w hc (h'.1.2 hw) hw (h'.2 (h'.1.2 hw))⟩⟩

theorem sameCap_trans {u v w : Value} (h : SameCap O P F Rep u v) (h' : SameCap O P F Rep v w) :
    SameCap O P F Rep u w :=
  ⟨fun S => (h.1 S).trans (h'.1 S), fun S hu =>
    have hv := (h.1 S).1 hu
    veq_trans hO hL.bool hu.1 hv.1 ((h'.1 S).1 hv).1 (h.2.1 S hu) (h'.2.1 S hv),
    fun T hT => (h.2.2.1 T hT).trans (h'.2.2.1 T hT), fun c f θ hc =>
      have h1 := h.2.2.2 c f θ hc
      have h2 := h'.2.2.2 c f θ hc
      ⟨h1.1.trans h2.1, fun hu => hL.trans c f θ u v w hc hu (h1.1.1 hu) (h2.1.1 (h1.1.1 hu)) (h1.2 hu)
        (h2.2 (h1.1.1 hu))⟩⟩

theorem capRep_same (v : Value) : SameCap O P F Rep v (capRep O P F Rep v) :=
  Classical.epsilon_spec (p := SameCap O P F Rep v) ⟨v, sameCap_refl hO hL v⟩

/-- The values of one class have one member that `capRep` chooses. -/
theorem capRep_eq {v w : Value} (h : SameCap O P F Rep v w) :
    capRep O P F Rep v = capRep O P F Rep w := by
  unfold capRep
  congr 1
  funext x
  exact propext ⟨sameCap_trans hO hL (sameCap_symm hO hL h), sameCap_trans hO hL h⟩

/-- The member of the class of a value of a shape is alike. -/
theorem capRep_alike {S : Shape} {v : Value} (h : Good O P F (BoolRep O P Rep) S v) :
    Alike O P F (BoolRep O P Rep) S v (capRep O P F Rep v) :=
  have hs := capRep_same (F := F) hO hL v
  ⟨h, (hs.1 S).1 h, hs.2.1 S h⟩

theorem capRep_typed {v : Value} {T : Ty} (hT : erase T = T) :
    O.has_type P (.Env [] []) (capRep O P F Rep v) T = O.has_type P (.Env [] []) v T :=
  ((capRep_same (F := F) hO hL v).2.2.1 T hT).symm

end

/-- Equivalent values are of one class, where the representations and the types of equivalent values are
alike. -/
theorem capRep_ev (hR : O.Respects) (hqa : Respecting QEquiv.SQ O.answer) (hs : RespRep P Rep)
    {v w : Value}
    (h : equiv_value v w = true) : capRep O P F Rep v = capRep O P F Rep w := by
  have hT : ∀ {v w : Value} {T : Ty}, equiv_value v w = true →
      O.has_type P (.Env [] []) v T = O.has_type P (.Env [] []) w T := fun {v w T} h => by
    obtain ⟨ps, hp, hd⟩ := Equivalent.refl_type (Equivalent.TEq.self []) Equivalent.Diag.nil T
    exact QEquiv.qe_eq hqa (q := .has_type P _ v T) (q' := .has_type P _ w T)
      (.has_type h ⟨[], [], [], [], [], rfl, rfl, ps, hp, Equivalent.Rel.same hd fun x =>
        Equivalent.lookup_refl [] x fun v _ => Equivalent.eqv_refl v⟩)
  have hsB : RespRep P (BoolRep O P Rep) := ⟨fun h hv => ⟨hs.rep h hv.1, hv.2⟩, fun h => hs.sort h.1⟩
  unfold capRep
  congr 1
  funext x
  have go : ∀ {v w : Value}, equiv_value v w = true → SameCap O P F Rep v x → SameCap O P F Rep w x := by
    intro v w h hv
    have hg : ∀ S, Good O P F (BoolRep O P Rep) S w → Good O P F (BoolRep O P Rep) S v := fun S hw =>
      have h' := Equivalent.eqv_symm h
      ⟨hasS_ev hR hsB hw.1 h', pos_ev hR hw.2 h'⟩
    have hg' : ∀ S, Good O P F (BoolRep O P Rep) S v → Good O P F (BoolRep O P Rep) S w := fun S hw =>
      ⟨hasS_ev hR hsB hw.1 h, pos_ev hR hw.2 h⟩
    exact ⟨fun S => ⟨fun hw => (hv.1 S).1 (hg S hw), fun hx => hg' S ((hv.1 S).2 hx)⟩,
      fun S hw => (veq_ev hR h).1 (hv.2.1 S (hg S hw)), fun T hT' => (hT h).symm.trans (hv.2.2.1 T hT'),
      fun c f θ hc =>
        have h' := hv.2.2.2 c f θ hc
        ⟨⟨fun hw => h'.1.1 (hs.rep (Equivalent.eqv_symm h) hw), fun hx => hs.rep h (h'.1.2 hx)⟩,
          fun hw => eqvH_ev hR hqa h (h'.2 (hs.rep (Equivalent.eqv_symm h) hw))⟩⟩
  exact propext ⟨go h, go (Equivalent.eqv_symm h)⟩

end

/-! ## The values that closures capture -/

/-- The value of the binding is replaced by the one that `r` gives. -/
def mapBind (r : Value → Value) : Binding → Binding
  | .Binding x v => .Binding x (r v)

theorem lookup_mapBind {r : Value → Value} {x : Id} : ∀ {vs : List Binding},
    lookup_var (vs.map (mapBind r)) x = match lookup_var vs x with
      | .Ok v => .Ok (r v)
      | .Stuck => .Stuck
      | .OutOfFuel => .OutOfFuel
  | [] => by simp [lookup_var]
  | .Binding y v :: vs => by
    simp only [List.map_cons, mapBind, lookup_var]
    split
    · rfl
    · exact lookup_mapBind

/-- The closure where the values that it captures are replaced by those that `r` gives. -/
def mapCaps (r : Value → Value) : Value → Value
  | .ClosureV ps b (.Env tys vs) => .ClosureV ps b (.Env tys (vs.map (mapBind r)))
  | v => v

theorem mapCaps_id (v : Value) : mapCaps (fun w => w) v = v := by
  cases v with
  | ClosureV ps b e =>
    obtain ⟨tys, vs⟩ := e
    have : mapBind (fun w => w) = id := funext fun b => by cases b; rfl
    simp [mapCaps, this]
  | _ => rfl

/-- The member that closures capture in place of the value `v`, by the choice `ch`, which gives it as the
member of the tuple of `v` alone. Those of values of quotients are chosen on their own by `ch`: they are the
ones that are read, which may have other types. -/
def capOf (ch : Value → Value) (v : Value) : Value :=
  match ch (.TupleV [v]) with
  | .TupleV [w] => w
  | _ => v

/-- The choice that `e` makes, and `c` for the values that closures capture (`capOf`). -/
def withCaps (c e : Value → Value) : Value → Value
  | .TupleV [v] => .TupleV [c v]
  | a => e a

theorem withCaps_adt {c e : Value → Value} (k : Id) (tps : List Ty) (vs : List Value) :
    withCaps c e (.ADTV k tps vs) = e (.ADTV k tps vs) := rfl

theorem capOf_with {ch c : Value → Value} (h : ∀ v, ch (.TupleV [v]) = .TupleV [c v]) (v : Value) :
    capOf ch v = c v := by simp only [capOf, h]

theorem withCaps_ev {c e : Value → Value} {a b : Value} (h : equiv_value a b = true)
    (hc : ∀ {v w}, equiv_value v w = true → c v = c w) (he : e a = e b) :
    withCaps c e a = withCaps c e b := by
  have hs := (Equivalent.eqv_iff _ _).1 h
  unfold withCaps
  split
  · next v =>
    obtain ⟨ws, rfl, hw⟩ := hs
    match ws, hw with
    | [w], hw =>
      simp only [Equivalent.values_cons, Bool.and_eq_true] at hw
      simp only [hc hw.1]
    | [], hw => simp at hw
    | _ :: _ :: _, hw => simp at hw
  · next ha =>
    split
    · next w =>
      obtain ⟨ws, rfl, hw⟩ := (Equivalent.eqv_iff _ _).1 (Equivalent.eqv_symm h)
      match ws, hw with
      | [w], _ => exact absurd rfl (ha w)
      | [], hw => simp at hw
      | _ :: _ :: _, hw => simp at hw
    · exact he

/-- The scalar types, but for characters, whose sets closures capture as they are. -/
def scalarT : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | _ => false

/-- The values that closures capture as a member of their class: sets, but for those of scalars, bags, and
values of quotients. -/
def isCap (P : Program) : Value → Bool
  | .SetV b _ => !scalarT (erase b)
  | .BagV _ _ => true
  | .ADTV c _ _ => (sort_equality P c).isSome
  | _ => false

/-- What closures capture in place of the value `v`: a member of its class (`capOf`), where `v` is of
`isCap`. -/
def capMem (P : Program) (ch : Value → Value) (v : Value) : Value :=
  if isCap P v then capOf ch v else v

theorem isCap_ev {P : Program} {v w : Value} (h : equiv_value v w = true) : isCap P v = isCap P w := by
  have hs := (Equivalent.eqv_iff _ _).1 h
  cases v with
  | SetV => obtain ⟨_, _, rfl, he, _⟩ := hs; simp only [isCap, he]
  | BagV => obtain ⟨_, _, rfl, _⟩ := hs; rfl
  | ADTV => obtain ⟨_, rfl, _⟩ := hs; rfl
  | TupleV => obtain ⟨_, rfl, _⟩ := hs; rfl
  | MapV => obtain ⟨_, _, _, _, rfl, _⟩ := hs; rfl
  | ClosureV ps b e => cases e; obtain ⟨_, _, _, _, _, rfl, _⟩ := hs; rfl
  | PropV t e => cases e; obtain ⟨_, _, _, _, rfl, _⟩ := hs; rfl
  | _ => cases hs; rfl

/-- Equivalent closures whose values are replaced by equivalent ones are equivalent. -/
theorem mapCaps_ev {r : Value → Value} (hr : ∀ {v w}, equiv_value v w = true → equiv_value (r v) (r w) = true)
    {v w : Value} (h : equiv_value v w = true) : equiv_value (mapCaps r v) (mapCaps r w) = true := by
  cases v with
  | ClosureV ps b e =>
    obtain ⟨tys, vs⟩ := e
    obtain ⟨qs, c, tys2, us, pairs, rfl, hp, hc⟩ := (Equivalent.eqv_iff _ _).1 h
    refine (Equivalent.eqv_iff _ _).2 ⟨qs, c, tys2, _, pairs, rfl, hp, ?_⟩
    refine (Equivalent.captures_iff _ _ _).2 fun x y hm => ?_
    have h' := (Equivalent.captures_iff _ _ _).1 hc x y hm
    simp only [Equivalent.lookup_eq, lookup_mapBind] at h' ⊢
    revert h'
    cases lookup_var vs x <;> cases lookup_var us y <;> simp [Equivalent.lk]
    exact hr
  | PropV t e => cases e; obtain ⟨_, _, _, _, rfl, _⟩ := (Equivalent.eqv_iff _ _).1 h; exact h
  | _ =>
    have hw : mapCaps r w = w := by
      cases w with
      | ClosureV qs c e => have := (Equivalent.eqv_iff _ _).1 h; simp [Equivalent.Inv] at this
      | _ => rfl
    rw [hw]; exact h

end Inox.Quotient
