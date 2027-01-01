/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.ElemParts
public import Inox.Certify.NestClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The clauses of the typing symbols of sets and tuples of quotients

The query guards a quantifier over sets or tuples that hold values of quotients by a call of the typing symbol of the
type of its parameter (`Link.typSyms`), which holds of what the values of the type are lowered to (`SymHolds`). The
solver instantiates the quantifier at terms of the sort and unfolds the call into that of an element, and that of the
set without it. `symX` states where the symbols hold of the terms of the steps: of the variables that those of the input
are lowered to, of the empty set, of the sets of one such element, of the components of such tuples and the elements of
such sets, and of such a set without an element, each under the tests that the term is under. `symX_hold` proves that
the clauses hold.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge Inox.Joined Inox.Lowered
open Inox.Quotient (Veq)

/-- A type of the input, the kind of its values, and the sort that they are lowered to, as in an entry of
`Link.typSyms`. -/
abbrev LowTy := Ty × LK × Ty

/-- Whether the types, kinds and sorts are the same. -/
def lowTyB (a b : LowTy) : Bool := tyBeq a.1 b.1 && a.2.1.eqB b.2.1 && tyBeq a.2.2 b.2.2

section Check
variable (D : List Data)

/-- What a term that is made of ones that `V` gives a type of the input is lowered from, with the tests that it is
under: an element that the steps choose of a set, a set without an element, a component of a tuple, or a symbol that
`defs` defines as such a term. -/
def symStep (V : SmtTerm → Option (List SmtTerm × LowTy)) (defs : List (SmtTerm × SmtTerm)) (t : SmtTerm) :
    Option (List SmtTerm × LowTy) :=
  match t with
  | .map_diff a (.set_empty U) => match V a with
    | some (gs, .SetType T, .mset _ k, .SetType A) =>
      if U = trT D A then some (.not (.eq a (.set_empty U)) :: gs, T, k, A) else none
    | _ => none
  | .set_minus a (.set_singleton e) => match V a with
    | some (gs, .SetType T, .mset B k, .SetType A) =>
      if valTyB D A && decide (__smtx_typeof e = trT D A) then some (gs, .SetType T, .mset B k, .SetType A) else none
    | _ => none
  | .Apply (.DtSel s dd i j) a => match V a with
    | some (gs, .TupleType Ts, .tuple ks, .TupleType As) =>
      match findTuple D (trTs D As), Ts[j]?, ks[j]?, As[j]? with
      | some d, some T, some k, some A => if s = nm d.name ∧ dd = d.decl ∧ i = 0 then some (gs, T, k, A) else none
      | _, _, _, _ => none
    | _ => none
  | .UConst s A => defs.findSome? fun (p : SmtTerm × SmtTerm) => if p.1 = .UConst s A then V p.2 else none
  | _ => none

/-- What a term is lowered from, where `V` gives that of some terms, at most `n` steps away (`symStep`). -/
def lowTyOf (V : SmtTerm → Option (List SmtTerm × LowTy)) (defs : List (SmtTerm × SmtTerm)) :
    Nat → SmtTerm → Option (List SmtTerm × LowTy)
  | 0, t => V t
  | n + 1, t => (V t).or (symStep D (lowTyOf V defs n) defs t)

/-- Whether `t` is an integer or a Boolean, where `a` is the type of these. -/
def lowAtom (a : LowTy) (t : SmtTerm) : Bool := match a with
  | (.IntegerType, .int, .IntegerType) => decide (__smtx_typeof t = .Int)
  | (.BooleanType, .bool, .BooleanType) => decide (__smtx_typeof t = .Bool)
  | _ => false

/-- The tests under which the terms are what values of the types are lowered to, each at its kind and its sort, where
`V` gives those of each. -/
def lowComps (V : LowTy → SmtTerm → Option (List SmtTerm)) :
    List Ty → List LK → List Ty → List SmtTerm → Option (List SmtTerm)
  | [], [], [], [] => some []
  | T :: Ts, k :: ks, A :: As, e :: es => match V (T, k, A) e, lowComps V Ts ks As es with
    | some gs, some gs' => some (gs ++ gs')
    | _, _ => none
  | _, _, _, _ => none

/-- The tests under which the term is a tuple that one of the type of `a` is lowered to, where `V` gives those of its
components. -/
def lowTuple (V : LowTy → SmtTerm → Option (List SmtTerm)) (a : LowTy) (t : SmtTerm) : Option (List SmtTerm) :=
  match a with
  | (.TupleType Ts, .tuple ks, .TupleType As) => match findTuple D (trTs D As), smtHead t with
    | some d, .DtCons s dd i =>
      if s = nm d.name ∧ dd = d.decl ∧ i = 0 then lowComps V Ts ks As (smtArgs t) else none
    | _, _ => none
  | _ => none

/-- The tests under which the term is what a value of `a` is lowered to, if it is one: the empty set, the set of one
element, a union of two sets of elements of a kind that `J` accepts, a symbol that `defs` defines, a tuple, or an
integer or a Boolean, where `V` gives the tests of its parts and of the definition. -/
def lowForm (J : LK → Bool) (V : LowTy → SmtTerm → Option (List SmtTerm)) (defs : List (SmtTerm × SmtTerm)) (a : LowTy) (t : SmtTerm) :
    Option (List SmtTerm) :=
  match t, a with
  | .set_empty U, (.SetType T, .mset B _, .SetType A) =>
    if U = trT D A ∧ B.all (tyBeq (erase T)) = true then some [] else none
  | .set_singleton e, (.SetType T, .mset B k, .SetType A) =>
    if B.all (tyBeq (erase T)) then V (T, k, A) e else none
  | .set_union x y, (.SetType T, .mset B k, .SetType A) =>
    if J k then match V (.SetType T, .mset B k, .SetType A) x, V (.SetType T, .mset B k, .SetType A) y with
      | some gs, some gs' => some (gs ++ gs')
      | _, _ => none
    else none
  | .UConst s A, a => if lowAtom a (.UConst s A) then some [] else
    defs.findSome? fun (p : SmtTerm × SmtTerm) => if p.1 = .UConst s A then V a p.2 else none
  | t, a => if lowAtom a t then some [] else lowTuple D V a t

/-- The tests of the term where `V` gives that it is what a value of `a` is lowered to. -/
def lowIs (V : SmtTerm → Option (List SmtTerm × LowTy)) (a : LowTy) (t : SmtTerm) : Option (List SmtTerm) :=
  match V t with
  | some (gs, b) => if lowTyB a b then some gs else none
  | none => none

/-- The tests under which the term is what a value of `a` is lowered to, if it is one: one that `V` gives the type, or
one of `lowForm`, at most `n` steps away. -/
def lowTests (J : LK → Bool) (V : SmtTerm → Option (List SmtTerm × LowTy)) (defs : List (SmtTerm × SmtTerm)) :
    Nat → LowTy → SmtTerm → Option (List SmtTerm)
  | 0, a, t => lowIs V a t
  | n + 1, a, t => (lowIs V a t).or (lowForm D J (lowTests J V defs n) defs a t)

end Check

/-! ## Values that the symbols hold of -/

section Values
variable {O : Oracle} {Ps : Program} {S : LSig} {C : Lowered.Codes} {Cd : Vals} {CT : DCodes}

/-- The elements of a set that a value of a type of sets is lowered to are lowered from elements of it. -/
theorem symHolds_elem (hO : O.Sound) (hTW : O.Answered) {T : Ty} {B : Option Ty} {k : LK} {b : Ty} {xs : List Value}
    (h : SymHolds O Ps S C Cd CT (.SetType T) (.mset B k) (.SetV b xs)) :
    ∀ x ∈ xs, SymHolds O Ps S C Cd CT T k x := by
  obtain ⟨v, h1, h2, h3⟩ := h
  intro x hx
  cases h2 with
  | mset hh _ _ =>
    unfold VK at h3
    obtain ⟨u, hu, hux⟩ := h3.2 x hx
    refine ⟨u, fun E hE => ?_, hh u hu, hux⟩
    obtain ⟨_, _, e, -, h, -⟩ := (has_type_set hO hTW).mp (h1 E hE)
    cases e
    exact h u hu

/-- The components of a tuple that a value of a type of tuples is lowered to are lowered from those of it. -/
theorem symHolds_comp (hO : O.Sound) (hTW : O.Answered) {Ts : List Ty} {ks : List LK} {us : List Value}
    (h : SymHolds O Ps S C Cd CT (.TupleType Ts) (.tuple ks) (.TupleV us)) {j : Nat} {T : Ty} {k : LK} {u : Value}
    (hT : Ts[j]? = some T) (hk : ks[j]? = some k) (hu : us[j]? = some u) : SymHolds O Ps S C Cd CT T k u := by
  obtain ⟨v, h1, h2, h3⟩ := h
  obtain ⟨vs, rfl, -⟩ := (has_type_tuple hO hTW).mp (h1 (.Env [] []) rfl)
  have key : ∀ {ks : List LK} {vs us : List Value} {j : Nat}, Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.cmap C ks vs us CT → ks[j]? = some k → us[j]? = some u →
      ∃ v, vs[j]? = some v ∧ Has S.kinds Cd k v ∧ VK S.cmap C k v u CT := by
    intro ks
    induction ks with
    | nil => intro _ _ _ _ _ h; simp at h
    | cons k0 ks ih =>
      intro vs us j h h' hk hu
      cases h with
      | tupleCons hh hr =>
        cases us with
        | nil => simp [VKs] at h'
        | cons u0 us =>
          simp only [VKs] at h'
          cases j with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hu; subst hk hu; exact ⟨_, rfl, hh, h'.1⟩
          | succ j => simp only [List.getElem?_cons_succ] at hk hu ⊢; exact ih hr h'.2 hk hu
  simp only [VK] at h3
  obtain ⟨v, hv, h4, h5⟩ := key h2 h3 hk hu
  refine ⟨v, fun E hE => ?_, h4, h5⟩
  obtain ⟨_, e, h⟩ := (has_type_tuple hO hTW).mp (h1 E hE)
  cases e
  exact Inox.Bridge.forall₂_getElem? (R := fun v t => O.has_type Ps E v t = true) h hv hT

open Classical in
/-- A set of elements of one that a value of a type of sets is lowered to is lowered from one of the type too. -/
theorem symHolds_sub (hO : O.Sound) (hTW : O.Answered) (hc : ∀ xs, Lowered.Dist O Ps xs → Cd.coll xs) {T : Ty} {B : Option Ty}
    {k : LK} {b b' : Ty} {xs ys : List Value}
    (h : SymHolds O Ps S C Cd CT (.SetType T) (.mset B k) (.SetV b xs)) (hs : ∀ y ∈ ys, y ∈ xs) :
    SymHolds O Ps S C Cd CT (.SetType T) (.mset B k) (.SetV b' ys) := by
  obtain ⟨v, h1, h2, h3⟩ := h
  cases h2 with
  | @mset _ _ A' us hh hA hn hd =>
  unfold VK at h3
  have hf : (us.filter fun u => decide (∃ y ∈ ys, VK S.cmap C k u y CT)).Sublist us := List.filter_sublist
  obtain ⟨_, _, e, -, -, f, hdd⟩ := (has_type_set hO hTW).mp (h1 (.Env [] []) rfl)
  cases e
  have hdd : Lowered.Dist O Ps (us.filter fun u => decide (∃ y ∈ ys, VK S.cmap C k u y CT)) := dist_sublist hO hf ⟨f, hdd⟩
  refine ⟨.SetV A' (us.filter fun u => decide (∃ y ∈ ys, VK S.cmap C k u y CT)), fun E hE => ?_, ?_, ?_⟩
  · obtain ⟨_, _, e, hb, h, -⟩ := (has_type_set hO hTW).mp (h1 E hE)
    cases e
    exact (has_type_set hO hTW).mpr ⟨_, _, rfl, hb, fun x hx => h x (hf.subset hx), hdd⟩
  · exact .mset (fun x hx => hh x (hf.subset hx)) hA (prims_distinct_sublist hf hn) (hc _ hdd)
  · unfold VK
    refine ⟨fun u hu => ?_, fun y hy => ?_⟩
    · simpa using (List.mem_filter.mp hu).2
    · obtain ⟨u, hu, hy'⟩ := h3.2 y (hs y hy)
      exact ⟨u, List.mem_filter.mpr ⟨hu, by simpa using ⟨y, hy, hy'⟩⟩, hy'⟩

/-- The set of no elements, or of one that a value of a type is lowered to, is lowered from a set of the type. -/
theorem symHolds_single (hO : O.Sound) (hTW : O.Answered) (hc : ∀ xs, Lowered.Dist O Ps xs → Cd.coll xs) {T : Ty}
    {B : Option Ty} (hB : B.all (tyBeq (erase T)) = true) {k : LK} {b : Ty} {xs : List Value}
    (hx : xs.length ≤ 1) (h : ∀ x ∈ xs, SymHolds O Ps S C Cd CT T k x) :
    SymHolds O Ps S C Cd CT (.SetType T) (.mset B k) (.SetV b xs) := by
  have hs : StoredAt B T := fun T' h => by subst h; exact tyBeq_eq _ _ hB
  have key : ∀ us : List Value, (∀ u ∈ us, ∀ E, env_types E = [] → O.has_type Ps E u T = true) →
      (∀ u ∈ us, Has S.kinds Cd k u) → Lowered.Dist O Ps us → prims_distinct us = true →
      Pm (fun x x' => VK S.cmap C k x x' CT) us xs →
      SymHolds O Ps S C Cd CT (.SetType T) (.mset B k) (.SetV b xs) := fun us h1 h2 h3 h4 h5 =>
    ⟨.SetV T us, fun E hE => (has_type_set hO hTW).mpr ⟨_, _, rfl, by
      rw [hE, resolve_empty hO], fun x hx => h1 x hx E hE, h3⟩, .mset h2 hs h4 (hc _ h3),
      by unfold VK; exact h5⟩
  match xs, hx with
  | [], _ => exact key [] (by simp) (by simp) dist_nil (by simp [prims_distinct]) ⟨by simp, by simp⟩
  | [x], _ =>
    obtain ⟨u, h1, h2, h3⟩ := h x (.head _)
    exact key [u] (by simpa using h1) (by simpa using h2) ((dist_cons hO).mpr ⟨by simp, dist_nil⟩)
      ((prims_distinct_iff _).mpr (by simp)) ⟨by simpa using h3, by simpa using h3⟩

/-- The semantics compares the values of the kind `k`, and those that it finds equal are lowered to the same values. -/
def EqLow (O : Oracle) (Ps : Program) (S : LSig) (C : Lowered.Codes) (Cd : Vals) (CT : DCodes) (k : LK) : Prop :=
  ∀ x y, Has S.kinds Cd k x → Has S.kinds Cd k y → Veq O Ps x x true ∧ (∃ b, Veq O Ps y x b) ∧
    (Veq O Ps y x true → ∀ x', VK S.cmap C k x x' CT → VK S.cmap C k y x' CT)

open Classical in
/-- The distinct values of `xs` and those of `ys` that are equal to none of these: each value of `ys` is equal to one. -/
theorem dist_join (hO : O.Sound) {P : Value → Prop} (hP : ∀ x y, P x → P y → Veq O Ps x x true ∧ ∃ b, Veq O Ps y x b) :
    ∀ {ys xs : List Value}, (∀ x ∈ xs, P x) → (∀ y ∈ ys, P y) → Lowered.Dist O Ps xs → prims_distinct xs = true →
      ∃ zs, Lowered.Dist O Ps zs ∧ prims_distinct zs = true ∧ (∀ z ∈ zs, z ∈ xs ∨ z ∈ ys) ∧ (∀ x ∈ xs, x ∈ zs) ∧
        ∀ y ∈ ys, ∃ z ∈ zs, Veq O Ps z y true
  | [], xs, _, _, hd, hp => ⟨xs, hd, hp, fun _ h => .inl h, fun _ h => h, by simp⟩
  | y :: ys, xs, hx, hy, hd, hp => by
    obtain ⟨hy0, hy⟩ := List.forall_mem_cons.mp hy
    by_cases h : ∃ x ∈ xs, Veq O Ps x y true
    · obtain ⟨zs, h1, h2, h3, h4, h5⟩ := dist_join hO hP hx hy hd hp
      obtain ⟨x, hx1, he⟩ := h
      exact ⟨zs, h1, h2, fun z hz => (h3 z hz).imp_right (.tail _), h4,
        List.forall_mem_cons.mpr ⟨⟨x, h4 x hx1, he⟩, h5⟩⟩
    · have hne : ∀ x ∈ xs, Veq O Ps x y false := fun x hx1 => by
        obtain ⟨b, hb⟩ := (hP y x hy0 (hx x hx1)).2
        cases b with
        | true => exact absurd ⟨x, hx1, hb⟩ h
        | false => exact hb
      obtain ⟨zs, h1, h2, h3, h4, h5⟩ := dist_join hO hP (xs := y :: xs) (List.forall_mem_cons.mpr ⟨hy0, hx⟩) hy
        ((dist_cons hO).mpr ⟨fun _ x hx1 _ => (Inox.Quotient.veq_iff hO).mp (hne x hx1), hd⟩)
        ((prims_distinct_iff _).mpr (List.pairwise_cons.mpr ⟨fun x hx1 _ e => by
          subst e
          exact Bool.noConfusion (Inox.Quotient.veq_unique (hne _ hx1) (hP _ _ hy0 hy0).1), (prims_distinct_iff _).mp hp⟩))
      exact ⟨zs, h1, h2, fun z hz => (h3 z hz).elim (fun h => (List.mem_cons.mp h).elim (fun h => .inr (h ▸ .head _)) .inl)
          fun h => .inr (.tail _ h), fun x hx1 => h4 x (.tail _ hx1),
        List.forall_mem_cons.mpr ⟨⟨y, h4 y (.head _), (hP _ _ hy0 hy0).1⟩, h5⟩⟩

/-- The union of two sets that values of a type of sets are lowered to is lowered from one of the type too. -/
theorem symHolds_union (hO : O.Sound) (hTW : O.Answered) (hc : ∀ xs, Lowered.Dist O Ps xs ↔ Cd.coll xs) {T : Ty} {B : Option Ty}
    {k : LK} (hk : EqLow O Ps S C Cd CT k) {b b' b2 : Ty} {xs ys : List Value}
    (h : SymHolds O Ps S C Cd CT (.SetType T) (.mset B k) (.SetV b xs))
    (h' : SymHolds O Ps S C Cd CT (.SetType T) (.mset B k) (.SetV b' ys)) :
    SymHolds O Ps S C Cd CT (.SetType T) (.mset B k) (.SetV b2 (xs ++ ys)) := by
  obtain ⟨v, h1, h2, h3⟩ := h
  obtain ⟨v', h1', h2', h3'⟩ := h'
  cases h2 with
  | @mset _ _ A' us hh hA hn hd =>
  cases h2' with
  | @mset _ _ A2 us' hh' hA' hn' hd' =>
  unfold VK at h3 h3'
  obtain ⟨zs, z1, z2, z3, z4, z5⟩ := dist_join hO (P := Has S.kinds Cd k) (fun x y hx hy => ⟨(hk x y hx hy).1, (hk x y hx hy).2.1⟩)
    hh hh' ((hc _).mpr hd) hn
  refine ⟨.SetV A' zs, fun E hE => ?_, .mset (fun x hx => (z3 x hx).elim (hh x) (hh' x)) hA z2 ((hc _).mp z1), ?_⟩
  · obtain ⟨_, _, e, hb, h, -⟩ := (has_type_set hO hTW).mp (h1 E hE)
    obtain ⟨_, _, e', -, h', -⟩ := (has_type_set hO hTW).mp (h1' E hE)
    cases e; cases e'
    exact (has_type_set hO hTW).mpr ⟨_, _, rfl, hb, fun x hx => (z3 x hx).elim (h x) (h' x), z1⟩
  · unfold VK
    refine ⟨fun u hu => ?_, fun y hy => ?_⟩
    · rcases z3 u hu with hu | hu
      · obtain ⟨y, hy, hv⟩ := h3.1 u hu; exact ⟨y, List.mem_append_left _ hy, hv⟩
      · obtain ⟨y, hy, hv⟩ := h3'.1 u hu; exact ⟨y, List.mem_append_right _ hy, hv⟩
    · rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨u, hu, hv⟩ := h3.2 y hy; exact ⟨u, z4 u hu, hv⟩
      · obtain ⟨u, hu, hv⟩ := h3'.2 y hy
        obtain ⟨z, hz, he⟩ := z5 u hu
        exact ⟨z, hz, (hk u z (hh' u hu) ((z3 z hz).elim (hh z) (hh' z))).2.2 he _ hv⟩

/-- The tuple of values that ones of the types are lowered to is lowered from one of the type of tuples. -/
theorem symHolds_tuple (hO : O.Sound) (hTW : O.Answered) {Ts : List Ty} {ks : List LK} {us : List Value}
    (h : ∃ vs, (∀ E, env_types E = [] → List.Forall₂ (fun v t => O.has_type Ps E v t = true) vs Ts) ∧
      Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs S.cmap C ks vs us CT) :
    SymHolds O Ps S C Cd CT (.TupleType Ts) (.tuple ks) (.TupleV us) := by
  obtain ⟨vs, h1, h2, h3⟩ := h
  exact ⟨.TupleV vs, fun E hE => (has_type_tuple hO hTW).mpr ⟨vs, rfl, h1 E hE⟩, h2, by simpa only [VK] using h3⟩

end Values

/-! ## The terms -/

section Terms
variable [FunTyping] {O : Oracle} {Ps : Program} {S : LSig} {C : Lowered.Codes} {Cd : Vals} {CT : DCodes}
  {D : List Data} {M : SmtModel}

variable (O Ps S C Cd CT D M) in
/-- The tests are Booleans, and where they hold the term has a value that one of `a` is lowered to. -/
def LowTerm (t : SmtTerm) (gs : List SmtTerm) (a : LowTy) : Prop :=
  (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
    ((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) →
      ∃ v, HasV D v a.2.2 ∧ SymHolds O Ps S C Cd CT a.1 a.2.1 v ∧ __smtx_model_eval M t = trV D v)

/-- A symbol that the steps define as such a term is one. -/
theorem LowTerm.def {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true) {p : SmtTerm × SmtTerm} (hp : p ∈ defs)
    {gs : List SmtTerm} {a : LowTy} (h : LowTerm O Ps S C Cd CT D M p.2 gs a) :
    LowTerm O Ps S C Cd CT D M p.1 gs a := by
  refine ⟨h.1, fun hg => ?_⟩
  obtain ⟨v, a1, a2, a3⟩ := h.2 hg
  exact ⟨v, a1, a2, (eval_eq_true_eq (hdefs p hp) fun r hr => trV_ne_regLanV D _ _ (a3.symm.trans hr)).trans a3⟩

/-- The terms of `symStep` are such terms where those of `V` are. -/
theorem symStep_sound (hO : O.Sound) (hTW : O.Answered) (hc : ∀ xs, Lowered.Dist O Ps xs → Cd.coll xs)
    (hty : LogosTyping) (hD : dataCheck D = true) (hw : model_wf M)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {V : SmtTerm → Option (List SmtTerm × LowTy)}
    (hV : ∀ t gs a, V t = some (gs, a) → LowTerm O Ps S C Cd CT D M t gs a) {t : SmtTerm} {gs : List SmtTerm}
    {a : LowTy} (h : symStep D V defs t = some (gs, a)) : LowTerm O Ps S C Cd CT D M t gs a := by
  have hD' := dataOk_of_check hD
  unfold symStep at h
  split at h
  · next a U =>
    split at h
    swap
    · cases h
    next gs T B k A h1 =>
    split at h
    swap
    · cases h
    next hU =>
    cases h
    subst hU
    obtain ⟨g1, g2⟩ := hV _ _ _ h1
    refine ⟨List.forall_mem_cons.mpr ⟨?_, g1⟩, fun hg => ?_⟩
    · obtain ⟨b, hb⟩ := eval_eq_bool (__smtx_model_eval M a) (__smtx_model_eval M (.set_empty (trT D A)))
      exact ⟨!b, by simp only [__smtx_model_eval] at hb ⊢; rw [hb]; rfl⟩
    obtain ⟨hne, hg⟩ := List.forall_mem_cons.mp hg
    obtain ⟨v, a1, a2, a3⟩ := g2 hg
    obtain ⟨B1, xs, rfl, -, -, hxs⟩ := hasV_set a1
    obtain ⟨y, hy, he⟩ := eval_chosen hD' hw a1 a3 hne
    exact ⟨y, hxs y hy, symHolds_elem hO hTW a2 y hy, he⟩
  · next a e =>
    split at h
    swap
    · cases h
    next gs T B k A h1 =>
    split at h
    swap
    · cases h
    next he =>
    cases h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    obtain ⟨g1, g2⟩ := hV _ _ _ h1
    refine ⟨g1, fun hg => ?_⟩
    obtain ⟨v, a1, a2, a3⟩ := g2 hg
    obtain ⟨B1, xs, rfl, -, -, -⟩ := hasV_set a1
    obtain ⟨v, hvT, hev⟩ := val_of_typed hty hD he.1 hw he.2
    obtain ⟨zs, b1, b2, b3⟩ := hasV_minus_of hD' (p := fun x => x ∈ xs) a1 (fun _ h => h) hvT
    refine ⟨_, b1, symHolds_sub hO hTW hc a2 b2, b3 ▸ ?_⟩
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [a3]
    conv => lhs; arg 2; rw [__smtx_model_eval.eq_def]
    simp only
    rw [hev]
  · next s dd i j a =>
    split at h
    swap
    · cases h
    next gs Ts ks As h1 =>
    split at h
    swap
    · cases h
    next d T k A hd hT hk hA =>
    split at h
    swap
    · cases h
    next he =>
    obtain ⟨rfl, rfl, rfl⟩ := he
    cases h
    obtain ⟨g1, g2⟩ := hV _ _ _ h1
    refine ⟨g1, fun hg => ?_⟩
    obtain ⟨v, a1, a2, a3⟩ := g2 hg
    obtain ⟨us, rfl, hvs⟩ := hasV_tuple a1
    have hjl := (List.getElem?_eq_some_iff.mp hA).1
    have hl := hvs.length_eq
    have hw : us[j]? = some us[j] := List.getElem?_eq_getElem (by omega)
    exact ⟨us[j], Inox.Bridge.forall₂_getElem? hvs hw hA, symHolds_comp hO hTW a2 hT hk hw,
      eval_sel (tupSorts_spec (findTuple_spec hd).2).2 (by simp [trTs_eq, hl]) hw (a3.trans (trV_tuple hD' hd hvs))⟩
  · obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next he => exact he ▸ (hV _ _ _ h).def hdefs hp
  · cases h

theorem lowTyOf_sound (hO : O.Sound) (hTW : O.Answered) (hc : ∀ xs, Lowered.Dist O Ps xs → Cd.coll xs)
    (hty : LogosTyping) (hD : dataCheck D = true) (hw : model_wf M)
    {defs : List (SmtTerm × SmtTerm)} (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {V : SmtTerm → Option (List SmtTerm × LowTy)}
    (hV : ∀ t gs a, V t = some (gs, a) → LowTerm O Ps S C Cd CT D M t gs a) :
    ∀ (n : Nat) (t : SmtTerm) (gs : List SmtTerm) (a : LowTy), lowTyOf D V defs n t = some (gs, a) →
      LowTerm O Ps S C Cd CT D M t gs a
  | 0, t, gs, a, h => hV t gs a h
  | n + 1, t, gs, a, h => by
    rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · exact hV t gs a h
    · exact symStep_sound hO hTW hc hty hD hw hdefs (lowTyOf_sound hO hTW hc hty hD hw hdefs hV n) h

theorem lowIs_sound {V : SmtTerm → Option (List SmtTerm × LowTy)}
    (hV : ∀ t gs a, V t = some (gs, a) → LowTerm O Ps S C Cd CT D M t gs a) {a : LowTy} {t : SmtTerm}
    {gs : List SmtTerm} (h : lowIs V a t = some gs) : LowTerm O Ps S C Cd CT D M t gs a := by
  unfold lowIs at h
  split at h
  · next gs' b h1 =>
    split at h
    · next hb =>
      cases h
      simp only [lowTyB, Bool.and_eq_true] at hb
      obtain ⟨T, k, A⟩ := a
      obtain ⟨T', k', A'⟩ := b
      obtain rfl := tyBeq_eq _ _ hb.1.1
      obtain rfl := LK.eqB_eq _ _ hb.1.2
      obtain rfl := tyBeq_eq _ _ hb.2
      exact hV _ _ _ h1
    · cases h
  · cases h

/-- The integers and Booleans are such terms. -/
theorem lowAtom_sound (hO : O.Sound) (hty : LogosTyping) (hD : dataCheck D = true) (hw : model_wf M) {a : LowTy} {t : SmtTerm}
    (h : lowAtom a t = true) : LowTerm O Ps S C Cd CT D M t [] a := by
  unfold lowAtom at h
  refine ⟨fun _ h => (by cases h), fun _ => ?_⟩
  split at h
  · obtain ⟨v, hv, he⟩ := val_of_typed hty hD (T := .IntegerType) (by simp [valTyB, kind, invTyB, invTy]) hw (of_decide_eq_true h)
    obtain ⟨n, rfl⟩ : ∃ n, v = .IntV n := by cases v <;> simp [HasV] at hv ⊢
    exact ⟨_, hv, ⟨_, fun E _ => witV_typed hO (v := .IntV n) (T := .IntegerType) ((witV_kept rfl).mpr ⟨rfl, rfl⟩), .int n, by simp [VK]⟩, he⟩
  · obtain ⟨v, hv, he⟩ := val_of_typed hty hD (T := .BooleanType) (by simp [valTyB, kind, invTyB, invTy]) hw (of_decide_eq_true h)
    obtain ⟨n, rfl⟩ : ∃ n, v = .BoolV n := by cases v <;> simp [HasV] at hv ⊢
    exact ⟨_, hv, ⟨_, fun E _ => witV_typed hO (v := .BoolV n) (T := .BooleanType) ((witV_kept rfl).mpr ⟨rfl, rfl⟩), .bool n, by simp [VK]⟩, he⟩
  · cases h

/-- The terms of `lowComps` have the values of components of a tuple where those of `V` are such terms. -/
theorem lowComps_sound {V : LowTy → SmtTerm → Option (List SmtTerm)}
    (hV : ∀ a t gs, FragTy D a.2.2 → V a t = some gs → LowTerm O Ps S C Cd CT D M t gs a) :
    ∀ {Ts : List Ty} {ks : List LK} {As : List Ty} {es gs : List SmtTerm}, (∀ A ∈ As, FragTy D A) →
      lowComps V Ts ks As es = some gs → (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) ∧
        ((∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) → ∃ us, List.Forall₂ (HasV D) us As ∧
          es.map (__smtx_model_eval M) = us.map (trV D) ∧
          ∃ vs, (∀ E, env_types E = [] → List.Forall₂ (fun v t => O.has_type Ps E v t = true) vs Ts) ∧
            Has S.kinds Cd (.tuple ks) (.TupleV vs) ∧ VKs S.cmap C ks vs us CT) := by
  intro Ts ks As es gs hA h
  induction Ts generalizing ks As es gs with
  | nil =>
    cases ks <;> cases As <;> cases es <;> simp only [lowComps, reduceCtorEq] at h
    cases h
    exact ⟨by simp, fun _ => ⟨[], .nil, rfl, [], fun _ _ => .nil, .tupleNil, by simp [VKs]⟩⟩
  | cons T Ts ih =>
    obtain _ | ⟨k, ks⟩ := ks <;> obtain _ | ⟨A, As⟩ := As <;> obtain _ | ⟨e, es⟩ := es <;>
      simp only [lowComps, reduceCtorEq] at h
    split at h
    swap
    · cases h
    next gs1 gs2 h1 h2 =>
    cases h
    obtain ⟨a1, a2⟩ := hV (_, _, _) _ _ (hA A (.head _)) h1
    obtain ⟨b1, b2⟩ := ih (fun A h => hA A (.tail _ h)) h2
    refine ⟨fun g hg => (List.mem_append.mp hg).elim (a1 g) (b1 g), fun hg => ?_⟩
    obtain ⟨u, c1, ⟨v, c2, c3, c4⟩, c5⟩ := a2 fun g h => hg g (List.mem_append_left _ h)
    obtain ⟨us, d1, d2, vs, d3, d4, d5⟩ := b2 fun g h => hg g (List.mem_append_right _ h)
    exact ⟨u :: us, .cons c1 d1, by simp only [List.map_cons, c5, d2], v :: vs, fun E hE => .cons (c2 E hE) (d3 E hE),
      .tupleCons c3 d4, by simpa only [VKs] using ⟨c4, d5⟩⟩

/-- The tuples of `lowTuple` are such terms where those of `V` are. -/
theorem lowTuple_sound (hO : O.Sound) (hTW : O.Answered) (hD : DataOk D) {V : LowTy → SmtTerm → Option (List SmtTerm)}
    (hV : ∀ a t gs, FragTy D a.2.2 → V a t = some gs → LowTerm O Ps S C Cd CT D M t gs a) {a : LowTy} (hF : FragTy D a.2.2)
    {t : SmtTerm} {gs : List SmtTerm} (h : lowTuple D V a t = some gs) : LowTerm O Ps S C Cd CT D M t gs a := by
  unfold lowTuple at h
  split at h
  swap
  · cases h
  next Ts ks As =>
  split at h
  swap
  · cases h
  next d s dd i hd hs =>
  split at h
  swap
  · cases h
  next he =>
  obtain ⟨rfl, rfl, rfl⟩ := he
  obtain ⟨a1, a2⟩ := lowComps_sound hV (fragTy_tuple hF).1 h
  refine ⟨a1, fun hg => ?_⟩
  obtain ⟨us, b1, b2, b3⟩ := a2 hg
  exact ⟨.TupleV us, hasV_tuple_of hF b1, symHolds_tuple hO hTW b3,
    (eval_ctorSpine hD hs b1 b2).trans (trV_tuple hD hd b1).symm⟩

/-- The terms of `lowForm` are such terms where those of `V` are. -/
theorem lowForm_sound (hO : O.Sound) (hTW : O.Answered) (hc : ∀ xs, Lowered.Dist O Ps xs ↔ Cd.coll xs)
    (hty : LogosTyping) (hDc : dataCheck D = true) (hw : model_wf M) {J : LK → Bool} (hJ : ∀ k, J k = true → EqLow O Ps S C Cd CT k)
    (hD : DataOk D) {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {V : LowTy → SmtTerm → Option (List SmtTerm)}
    (hV : ∀ a t gs, FragTy D a.2.2 → V a t = some gs → LowTerm O Ps S C Cd CT D M t gs a) {a : LowTy} (hF : FragTy D a.2.2)
    {t : SmtTerm} {gs : List SmtTerm} (h : lowForm D J V defs a t = some gs) : LowTerm O Ps S C Cd CT D M t gs a := by
  unfold lowForm at h
  split at h
  · next U T B k A =>
    split at h
    swap
    · cases h
    next hU =>
    cases h
    obtain ⟨rfl, hB⟩ := hU
    have hF' := hF
    simp only [FragTy] at hF'
    refine ⟨fun _ h => (by cases h), fun _ => ⟨.SetV A [], hasV_set_of hF'.1 hF'.2 (by simp),
      symHolds_single hO hTW (fun xs => (hc xs).mp) hB (by simp) (by simp), ?_⟩⟩
    rw [Inox.TypedTerms.eval_set_empty, trV, trVl_eq, erase_frag hF'.1]
    rfl
  · next e T B k A =>
    split at h
    swap
    · cases h
    next hB =>
    have hF' := hF
    simp only [FragTy] at hF'
    obtain ⟨g1, g2⟩ := hV _ _ _ hF'.1 h
    refine ⟨g1, fun hg => ?_⟩
    obtain ⟨v, a1, a2, a3⟩ := g2 hg
    refine ⟨.SetV A [v], hasV_set_of hF'.1 hF'.2 (by simpa using a1),
      symHolds_single hO hTW (fun xs => (hc xs).mp) hB (by simp) (by simpa using a2), ?_⟩
    have hv := agrees_trV hD default _ _ a1
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [a3, singleton_eq, hv.1, trV, trVl_eq, erase_frag hF'.1]
    rfl
  · next x y T B k A =>
    split at h
    swap
    · cases h
    next hk =>
    split at h
    swap
    · cases h
    next gs1 gs2 h1 h2 =>
    cases h
    have hF' := hF
    simp only [FragTy] at hF'
    obtain ⟨a1, a2⟩ := hV _ _ _ hF h1
    obtain ⟨b1, b2⟩ := hV _ _ _ hF h2
    refine ⟨fun g hg => (List.mem_append.mp hg).elim (a1 g) (b1 g), fun hg => ?_⟩
    obtain ⟨u, c1, c2, c3⟩ := a2 fun g h => hg g (List.mem_append_left _ h)
    obtain ⟨w, d1, d2, d3⟩ := b2 fun g h => hg g (List.mem_append_right _ h)
    obtain ⟨B1, xs, rfl, e1, -, hxs⟩ := hasV_set c1
    obtain ⟨B2, ys, rfl, e2, -, hys⟩ := hasV_set d1
    have hall : ∀ x ∈ xs ++ ys, HasV D x A := fun x hx => (List.mem_append.mp hx).elim (hxs x) (hys x)
    refine ⟨.SetV A (xs ++ ys), hasV_set_of hF'.1 hF'.2 hall, symHolds_union hO hTW hc (hJ k hk) c2 d2, ?_⟩
    rw [__smtx_model_eval.eq_def]
    simp only
    rw [c3, d3, trV_retag xs e1 hF'.1, trV_retag ys e2 hF'.1]
    exact trV_union hD hF'.1 hxs hys hall (by simp)
  · split at h
    · next ha => cases h; exact lowAtom_sound hO hty hDc hw ha
    obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next he => exact he ▸ (hV _ _ _ hF h).def hdefs hp
  · split at h
    · next ha => cases h; exact lowAtom_sound hO hty hDc hw ha
    · exact lowTuple_sound hO hTW hD hV hF h

theorem lowTests_sound (hO : O.Sound) (hTW : O.Answered) (hc : ∀ xs, Lowered.Dist O Ps xs ↔ Cd.coll xs)
    (hty : LogosTyping) (hDc : dataCheck D = true) (hw : model_wf M) {J : LK → Bool} (hJ : ∀ k, J k = true → EqLow O Ps S C Cd CT k)
    (hD : DataOk D) {defs : List (SmtTerm × SmtTerm)}
    (hdefs : ∀ p ∈ defs, __smtx_model_eval M (.eq p.1 p.2) = .Boolean true)
    {V : SmtTerm → Option (List SmtTerm × LowTy)}
    (hV : ∀ t gs a, V t = some (gs, a) → LowTerm O Ps S C Cd CT D M t gs a) :
    ∀ (n : Nat) (a : LowTy) (t : SmtTerm) (gs : List SmtTerm), FragTy D a.2.2 → lowTests D J V defs n a t = some gs →
      LowTerm O Ps S C Cd CT D M t gs a
  | 0, a, t, gs, _, h => lowIs_sound hV h
  | n + 1, a, t, gs, hF, h => by
    rcases Option.or_eq_some_iff.mp h with h | ⟨-, h⟩
    · exact lowIs_sound hV h
    · exact lowForm_sound hO hTW hc hty hDc hw hJ hD hdefs (lowTests_sound hO hTW hc hty hDc hw hJ hD hdefs hV n) hF h

end Terms

/-! ## The clauses of the link -/

section Link
variable (R : InputRead) (r : TermSteps) (L : Link)

/-- The variables of the query that ones of the input are lowered to, with the types and kinds of these. -/
def symVars : List (SmtTerm × LowTy) :=
  R.vars.filterMap fun (x, _) => match R.vars.lookup x, L.ctx R x with
    | some T, some (.Variable y, k) => match (queryVars r).lookup y with
      | some A => if closedIn 100 [] (R.tyOf x T) then some (.UConst (nm y) (trT (dataOf r) A), R.tyOf x T, k, A) else none
      | none => none
    | _, _ => none

/-- The functions of the query of the typing symbols of `Link.typSyms`, with the entries of these. -/
def symSigs : List (Sig × LowTy) :=
  L.typSyms.filterMap fun (T, k, g, A) => ((sigsR r).find? fun s => s.name == g && !s.prop &&
    tyBeq (.TupleType (s.params.map Prod.snd)) (.TupleType [A]) && valTyB (dataOf r) A).map (·, T, k, A)

/-- The arguments of the calls of the typing symbols among the terms `ts`, with the calls, under which they are what
values of the types of the symbols are lowered to. -/
def symCallees (ts : List SmtTerm) : List (SmtTerm × List SmtTerm × LowTy) :=
  let gs := symSigs r L
  ts.filterMap fun t => match t with
    | .Apply f a => (gs.find? fun s => decide (f = ClassShape.head (dataOf r) s.1) &&
        decide (__smtx_typeof a = trT (dataOf r) s.2.2.2)).map fun s => (a, [t], s.2)
    | _ => none

/-- The kinds whose values the query compares as the semantics does (`EqLow`). -/
def eqLowK (R : InputRead) (L : Link) (es : List Id) (k : LK) : Bool :=
  keysIn (L.sig R).eqSorts k && repKind (comparedSorts es.contains (L.sig R).clSorts) k

theorem eqLowK_ok [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} {E : Bool → Id → Bool} (H : QuotBase E O R r L Q es F) {k : LK}
    (hk : eqLowK R L es k = true) :
    EqLow O R.program (L.sig R) (linkCodes E O R.program (linkCd O R.program))
      (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) k := by
  simp only [eqLowK, Bool.and_eq_true] at hk
  unfold EqLow
  intro x y hx hy
  have hs := H.hyps.bools hk.2 hx
  have hs' := H.hyps.bools hk.2 hy
  have hL := H.hyps.laws.bool
  exact ⟨Inox.Quotient.veq_refl H.hyps.sound hL hs, Inox.Quotient.veq_total H.hyps.sound hL hs' hs,
    fun he x' hv => (H.hyps.veq_low hk.1 hk.2 hx hy hv).mp (Inox.Quotient.veq_symm H.hyps.sound hL hs' hs he)⟩

/-- The clauses of the typing symbols of `Link.typSyms`: each holds of the variables of the input and of the terms of
the steps that `symStep` and `lowForm` build from these and from the arguments of the calls of typing symbols. -/
def symX (es : List Id) : List SmtTerm :=
  if L.typSyms.isEmpty then [] else
  let D := dataOf r
  let ts := stepSubterms r
  let defs := stepDefs r
  let vs := symVars R r L
  let cs := symCallees r L ts
  let V0 := fun t => vs.findSome? fun p => if p.1 = t then some ([], p.2) else none
  let V := lowTyOf D (fun t => (V0 t).or (cs.findSome? fun p => if p.1 = t then some p.2 else none)) defs 20
  let us := (vs.map (·.1) ++ ts).eraseDups
  (symSigs r L).flatMap fun (s, a) => us.flatMap fun t =>
    if __smtx_typeof t = trT D a.2.2 then
      -- the term itself may be the argument of the call, which then says nothing of it
      match (lowIs (fun t => (V0 t).or (symStep D V defs t)) a t).or (lowForm D (eqLowK R L es) (lowTests D (eqLowK R L es) V defs 20) defs a t) with
      | some gs =>
        let c := .Apply (ClassShape.head D s) t
        -- also as an equation, for the instances of quantifiers (`fixedCalls`)
        [impsOf gs c, .imp (gs.foldr .and (.Boolean true)) (.eq c (.Boolean true))]
      | none => []
    else []

/-- The calls of the typing symbols are Booleans, and hold of what values of the types of the symbols are lowered to. -/
theorem symSigs_holds [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} {E : Bool → Id → Bool} (hDc : dataCheck (dataOf r) = true)
    (H : QuotBase E O R r L Q es F) {M : SmtModel}
    (hC : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M) :
    ∀ p ∈ symSigs r L, FragTy (dataOf r) p.2.2.2 ∧ valTyB (dataOf r) p.2.2.2 = true ∧
      ∀ t v, HasV (dataOf r) v p.2.2.2 → __smtx_model_eval M t = trV (dataOf r) v →
        ∃ b, __smtx_model_eval M (.Apply (ClassShape.head (dataOf r) p.1) t) = .Boolean b ∧
          (b = true ↔ SymHolds O R.program (L.sig R) (linkCodes E O R.program (linkCd O R.program))
            (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) p.2.1 p.2.2.1 v) := by
  intro p hp
  obtain ⟨⟨T, k, g, A⟩, hm, h⟩ := List.mem_filterMap.mp hp
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  have hsm := List.mem_of_find?_eq_some hs
  have hs := List.find?_some hs
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨rfl, hpr⟩, hps⟩, hA⟩ := hs
  have hA' := hA
  simp only [valTyB, Bool.and_eq_true] at hA'
  refine ⟨fragTy_of_kind (foData_of_check hDc) hA'.1, hA, fun t v hv he => ?_⟩
  have h := (hC 1).1 s hsm hpr [] [v] _ (by rw [Ty.TupleType.inj (tyBeq_eq _ _ hps)]; exact .cons hv .nil)
    ((fcall_graph (H.syms.2.2 T k _ A hm) (by decide) _ _ _).trans rfl)
  simp only [List.map_cons, List.map_nil, applyAll] at h
  refine ⟨_, ?_, @decide_eq_true_iff _ (Classical.propDecidable _)⟩
  rw [ClassShape.head, eval_apply_plain M rfl, he, h]
  rfl

/-- The arguments of the calls of the typing symbols are what values of the types of the symbols are lowered to, where
the calls hold. -/
theorem symCallees_low [FunTyping] [ByResults] (hty : LogosTyping) {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} {E : Bool → Id → Bool} (hDc : dataCheck (dataOf r) = true)
    (H : QuotBase E O R r L Q es F) {M : SmtModel} (hw : model_wf M)
    (hC : ∀ m, CallsOk (linkGraph E O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    {ts : List SmtTerm} : ∀ p ∈ symCallees r L ts,
      LowTerm O R.program (L.sig R) (linkCodes E O R.program (linkCd O R.program))
        (quotVals E O R L es F) (linkCT O (linkCd O R.program) R L) (dataOf r) M p.1 p.2.1 p.2.2 := by
  intro p hp
  obtain ⟨t, -, h⟩ := List.mem_filterMap.mp hp
  split at h
  swap
  · cases h
  next f u =>
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h
  subst e
  have hq' := List.find?_some hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
  obtain ⟨rfl, hu⟩ := hq'
  obtain ⟨-, hA, hc⟩ := symSigs_holds hDc H hC q (List.mem_of_find?_eq_some hq)
  obtain ⟨v, hv, he⟩ := val_of_typed hty hDc hA hw hu
  obtain ⟨b, h1, h2⟩ := hc _ v hv he
  refine ⟨List.forall_mem_singleton.mpr ⟨b, h1⟩, fun h => ⟨v, hv, h2.1 ?_, he⟩⟩
  have := h _ (.head _)
  rw [h1] at this
  exact SmtValue.Boolean.inj this

/-- **The clauses `symX` hold** in the intended models of a solution of the query that a solution of the input gives. -/
theorem symX_holds [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} (hO : O.Sound) (hTW : O.Answered) (hty : LogosTyping) {vs' : List Value}
    {Own : Value → Ty → Prop} (hsrc : sourceCheck r = true)
    (H : QuotCtx (cmpSorts R.program) O R r L Q es F Own vs') {bs : List Binding}
    (hbs : bind_all ((queryVars r).map Prod.fst) vs' = .Ok bs) {M : SmtModel}
    (hsat : Satisfies M (extend r.base r.fresh))
    (hvars : ∀ x T, (queryVars r).lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ HasV (dataOf r) v T)
    (hC : ∀ m, CallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs) M) :
    ∀ c ∈ symX R r L es, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  have hDc := hsrc'.1.1.1.1
  have hD := dataOk_of_check hDc
  have hdefs := stepDefs_hold hsat
  unfold symX at hc
  split at hc
  · cases hc
  dsimp only at hc
  have hG := symSigs_holds hDc H.toQuotBase hC
  have hV0 : ∀ t gs a, ((symVars R r L).findSome? fun p => if p.1 = t then some ([], p.2) else none) = some (gs, a) →
      LowTerm O R.program (L.sig R) (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
        (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) (dataOf r) M t gs a := by
    intro t gs a h
    obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next he =>
    cases h
    subst he
    obtain ⟨⟨x, T0⟩, -, h⟩ := List.mem_filterMap.mp hp
    dsimp only at h
    split at h
    swap
    · cases h
    next T y k hT hx =>
    split at h
    swap
    · cases h
    next A hA =>
    split at h
    swap
    · cases h
    next hcl =>
    cases h
    obtain ⟨bi, bs1, e1, hE, -, -, hvty⟩ := H.vars
    rw [hbs] at e1; cases e1
    obtain ⟨u, hxu, hu, v', hv', h0⟩ := hE x _ _ hx
    have h0 := h0 0 (Int.le_refl _)
    rw [fevalA] at h0
    obtain ⟨w, hw, hwT⟩ := hvars y A hA
    cases h0.symm.trans hw
    refine ⟨fun _ h => (by cases h), fun _ => ⟨_, hwT, ⟨u, fun E hE => ?_, hu, hv'⟩, hV y A hA _ hw⟩⟩
    obtain ⟨tys, vars⟩ := E
    simp only [env_types] at hE
    subst hE
    exact has_type_closed_any hTW hcl (hvty x T u hT hxu)
  have hV1 : ∀ t gs a, ((symCallees r L (stepSubterms r)).findSome? fun p => if p.1 = t then some p.2 else none) =
      some (gs, a) →
      LowTerm O R.program (L.sig R) (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
        (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) (dataOf r) M t gs a := by
    intro t gs a h
    obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next he =>
    have h0 := symCallees_low hty hDc H.toQuotBase hsat.1 hC p hp
    rw [he, Option.some.inj h] at h0
    exact h0
  have hcl : ∀ xs, Lowered.Dist O R.program xs → (quotVals (cmpSorts R.program) O R L es F).coll xs := fun _ h => h
  have hW := lowTyOf_sound hO hTW hcl hty hDc hsat.1 hdefs (V := fun t =>
    ((symVars R r L).findSome? fun p => if p.1 = t then some ([], p.2) else none).or
      ((symCallees r L (stepSubterms r)).findSome? fun p => if p.1 = t then some p.2 else none))
    (fun t gs a h => (Option.or_eq_some_iff.mp h).elim (hV0 t gs a) fun h => hV1 t gs a h.2) 20
  obtain ⟨⟨s, a⟩, hs, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨t, -, hc⟩ := List.mem_flatMap.mp hc
  dsimp only at hc
  split at hc
  swap
  · cases hc
  next ht =>
  split at hc
  swap
  · cases hc
  next gs hgs =>
  obtain ⟨hF, hA, hG⟩ := hG _ hs
  obtain ⟨g1, g2⟩ : LowTerm O R.program (L.sig R) (linkCodes (cmpSorts R.program) O R.program (linkCd O R.program))
      (quotVals (cmpSorts R.program) O R L es F) (linkCT O (linkCd O R.program) R L) (dataOf r) M t gs a := by
    rcases Option.or_eq_some_iff.mp hgs with h | ⟨-, h⟩
    · exact lowIs_sound (fun t gs a h => (Option.or_eq_some_iff.mp h).elim (hV0 t gs a) fun h =>
        symStep_sound hO hTW hcl hty hDc hsat.1 hdefs hW h.2) h
    · have hJ := fun k (hk : eqLowK R L es k = true) => eqLowK_ok H.toQuotBase hk
      exact lowForm_sound hO hTW (fun _ => .rfl) hty hDc hsat.1 hJ hD hdefs
        (lowTests_sound hO hTW (fun _ => .rfl) hty hDc hsat.1 hJ hD hdefs hW 20) hF h
  obtain ⟨v, hv, he⟩ := val_of_typed hty hDc hA hsat.1 ht
  obtain ⟨b, h1, -⟩ := hG t v hv he
  have key : (∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) →
      __smtx_model_eval M (.Apply (ClassShape.head (dataOf r) s) t) = .Boolean true := fun h => by
    obtain ⟨w, a1, a2, a3⟩ := g2 h
    obtain ⟨b', h1, h2⟩ := hG t w a1 a3
    rw [h1, h2.2 a2]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact (impsOf_holds ⟨b, h1⟩ g1).2 key
  · have hand : ∀ gs : List SmtTerm, (∀ g ∈ gs, ∃ b, __smtx_model_eval M g = .Boolean b) →
        ∃ b, __smtx_model_eval M (gs.foldr .and (.Boolean true)) = .Boolean b ∧
          (b = true → ∀ g ∈ gs, __smtx_model_eval M g = .Boolean true) := by
      intro gs
      induction gs with
      | nil => exact fun _ => ⟨true, by simp only [List.foldr_nil, __smtx_model_eval], fun _ _ h => by cases h⟩
      | cons g gs ih =>
        intro hg
        obtain ⟨b, hb⟩ := hg g (.head _)
        obtain ⟨b', hb', h⟩ := ih fun g h => hg g (.tail _ h)
        refine ⟨b && b', ?_, fun h' => ?_⟩
        · show __smtx_model_eval_and (__smtx_model_eval M g) (__smtx_model_eval M (gs.foldr .and (.Boolean true))) = _
          rw [hb, hb']; rfl
        · obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp h'
          exact List.forall_mem_cons.mpr ⟨hb, h rfl⟩
    obtain ⟨b0, hb0, h0⟩ := hand gs g1
    show __smtx_model_eval_imp (__smtx_model_eval M _) (__smtx_model_eval_eq (__smtx_model_eval M _)
      (__smtx_model_eval M (.Boolean true))) = _
    rw [hb0]
    cases b0 with
    | true => rw [key (h0 rfl)]; simp only [__smtx_model_eval]; rfl
    | false => rw [h1]; cases b <;> simp only [__smtx_model_eval] <;> rfl

/-- The clauses of the elements, and of the parts of these, of the terms that typing symbols are called at, where the
calls hold: those of quotients are their own classes, and those of sorts satisfy the invariants of these. -/
def symElemsX (R : InputRead) (r : TermSteps) (L : Link) (Q : Quots) (es : List Id) : List SmtTerm :=
  if L.typSyms.isEmpty || !instsApart R L es then [] else
  let ts := stepSubterms r
  let cs := (symCallees r L ts).filter fun p =>
    repKind es.contains p.2.2.2.1 && (wrapsIn p.2.2.2.1).all (tauWrap L)
  elemClausesWith (dataOf r) (sigsR r) (queryVars r) (termTy (cs.map fun p => (p.1, p.2.1, p.2.2.2.2)))
    (quotClasses R r L Q es) (elemInvs R r L es) (stepDefs r) ts

/-- **The clauses `symElemsX` hold** in the intended models of a solution of the query that a solution of the input
gives. -/
theorem symElemsX_holds [FunTyping] [ByResults] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link} {Q : Quots}
    {es : List Id} {F : Value → Prop} (hO : O.Sound) (hTW : O.TypingWF R.program) (hty : LogosTyping)
    (hqt : quotTypesCheck R L es = true) (hh : heldOk R.funs R.ctors R.sorts = true) (hsrc : sourceCheck r = true)
    (H : QuotBase (cmpSorts R.program) O R r L Q es F) {bs : List Binding} {M : SmtModel}
    (hsat : Satisfies M (extend r.base r.fresh))
    (hvars : ∀ x T, (queryVars r).lookup x = some T → ∃ v, lookup_var bs x = .Ok v ∧ HasV (dataOf r) v T)
    (hown : ∀ q ∈ quotClasses R r L Q es, ∀ x, (queryVars r).lookup x = some (.ADTType q.d []) →
      ∀ v, lookup_var bs x = .Ok v →
      ClassOf (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) q v v)
    (hC : ∀ m, CallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hPC : ∀ m, PCallsOk (linkGraph (cmpSorts R.program) O R r L Q es F) O (linkProgram R r L) (dataOf r) (sigsR r) m M)
    (hV : VarsOk (dataOf r) (queryVars r) (.Env [] bs) M) :
    ∀ c ∈ symElemsX R r L Q es, __smtx_model_eval M c = .Boolean true := by
  intro c hc
  unfold symElemsX at hc
  split at hc
  · cases hc
  next hap =>
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hap
  have hsrc' := hsrc
  simp only [sourceCheck, Bool.and_eq_true] at hsrc'
  refine elemClausesWith_hold hty hsat.1 hC hPC hV (fun q hq => quotClasses_ok hO hTW hqt H hh hq) hvars hown
    (fun t gs T h => ?_) (stepDefs_hold hsat) c hc
  obtain ⟨p, hp, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  swap
  · cases h
  next ht =>
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  subst ht
  obtain ⟨hq, hk⟩ := List.mem_filter.mp hq
  simp only [Bool.and_eq_true] at hk
  obtain ⟨g1, g2⟩ := symCallees_low hty hsrc'.1.1.1.1 H hsat.1 hC q hq
  refine ⟨g1, fun h => ?_⟩
  obtain ⟨v, hv, ⟨u, -, hu, hvk⟩, he⟩ := g2 h
  refine ⟨v, hv, fun w d hw => ?_, he⟩
  obtain ⟨a1, a2⟩ := lowOf_inside H ⟨_, u, hk.1, hu, hvk, hk.2⟩ hv hw
  exact ownOrHeld_low hO hTW hqt hh H hap.2 a1 a2

end Link

end Inox.Certify
