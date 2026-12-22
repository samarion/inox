/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.BagOrder
import Inox.FSound
import Inox.MonoAll

/-!
# The equality of the encoder of bags is an equivalence

The encoder makes a bag the class of a tree under its function `equals`, which compares the
multiplicities of the elements of both trees. Every tree of the datatype whose elements have
multiplicities of zero or more, as its invariant says, encodes a bag (`tree_enc`), so that
`equals` decides whether two trees give the same multiplicities (`tree_equal`). On these trees it
gives a Boolean with some fuel, and is reflexive, symmetric and transitive
(`equals_equivalence`): the laws that the equality of a quotient sort has to satisfy. What the
encoder makes of bag operations respects it: the function `get` (`get_congr`) and the nodes of the
operations (`node_congr`). A value of the type of the trees is such a tree (`tree_of_typed`), where
the datatype has no other constructors.
-/

namespace Inox.Bags
open Inox.Semantics Inox.Encoded

/-- Two results of a call that don't run out of fuel are the same. -/
theorem call_det {O : Oracle} {P : Program} {g : Bool} (hO : O.Sound) {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {n m : Int}
    (h : call O P g n f tps tenv vs ≠ .OutOfFuel) (h' : call O P g m f tps tenv vs ≠ .OutOfFuel) :
    call O P g n f tps tenv vs = call O P g m f tps tenv vs := by
  rcases Int.le_total n m with hnm | hnm
  · exact ((Inox.Bridge.call_mono_all hO hnm f tps tenv vs).resolve_left h).symm
  · exact (Inox.Bridge.call_mono_all hO hnm f tps tenv vs).resolve_left h'

/-- The trees of the encoder whose elements are of `K` and of multiplicities of zero or more. -/
inductive Tree (N : Names) (K : Value → Prop) : Value → Prop where
  | leaf (tps : List Ty) : Tree N K (.ADTV N.leaf tps [])
  | elem (tps : List Ty) (v : Value) (n : Int) (hv : K v) (hn : 0 ≤ n) :
      Tree N K (.ADTV N.elem tps [v, .IntV n])
  | node (tps : List Ty) (op : Int) (a b : Value) (ha : Tree N K a) (hb : Tree N K b) :
      Tree N K (.ADTV N.node tps [.IntV op, a, b])

section
variable {O : Oracle} {P : Program} {N : Names} {K : Value → Prop} {E : Value → Value → Bool}

/-- Every tree encodes a bag. -/
theorem tree_enc (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) (hE : KeyEq O P K E)
    {t : Value} (h : Tree N K t) :
    ∃ xs, Canon E K xs ∧ Enc O P N K E xs t := by
  induction h with
  | leaf tps => exact ⟨[], trivial, enc_empty tps⟩
  | elem tps v n hv hn =>
    have hm : ∀ w, K w → Mult O P N (.ADTV N.elem tps [v, .IntV n]) w 0
        (if E v w then n else 0) := fun w hw =>
      Mult.elem (N := N) tps v w n (E v w) (fun f => hE.eq f v w hv hw)
    by_cases h0 : 0 < n
    · exact ⟨[.BagEntry v n], ⟨hv, h0, rfl, trivial⟩, ⟨_, _, .elem tps v n hv⟩, 0, hm⟩
    · obtain rfl : n = 0 := by omega
      exact ⟨[], trivial, ⟨_, _, .elem tps v 0 hv⟩, 0, fun w hw => by simpa [mult] using hm w hw⟩
  | node tps op a b _ _ iha ihb =>
    obtain ⟨xs, hxs, ha⟩ := iha
    obtain ⟨ys, hys, hb⟩ := ihb
    by_cases h0 : op = 0
    · subst h0
      exact ⟨_, canon_addAll hE hxs hys, enc_union hE hxs hys ha hb tps⟩
    by_cases h1 : op = 1
    · subst h1
      exact ⟨_, canon_merge hE .DifferenceOp ys (acc := []) trivial hxs,
        enc_difference hE hxs hys ha hb tps⟩
    -- the function `get` takes any other operation for the intersection
    obtain ⟨_, _, h2⟩ := enc_intersection hE hxs hys ha hb tps
    obtain ⟨⟨_, _, s1⟩, d1, k1⟩ := ha
    obtain ⟨⟨_, _, s2⟩, d2, k2⟩ := hb
    refine ⟨_, canon_merge hE .IntersectionOp ys (acc := []) trivial hxs,
      ⟨_, _, .node tps _ _ _ _ _ _ _ s1 s2⟩, max d1 d2 + 1, fun w hw => ?_⟩
    rw [mult_func hO hN hP (h2 w hw) (.node tps 2 a b w d1 d2 _ _ (k1 w hw) (k2 w hw))]
    simpa [combine, h0, h1] using Mult.node tps op a b w d1 d2 _ _ (k1 w hw) (k2 w hw)

open Classical in
/-- `equals` decides whether two trees give each element the same multiplicity, which is `m`. -/
theorem tree_equal (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) :
    ∃ m : Value → Value → Int,
      (∀ t, Tree N K t → ∃ d, ∀ w, K w → Mult O P N t w d (m t w)) ∧
      ∀ s t, Tree N K s → Tree N K t → ∀ tps,
      ∃ n, call O P false n eq tps [] [s, t] =
        .Ok (.BoolV (decide (∀ w, K w → m s w = m t w))) := by
  refine ⟨fun t => if h : Tree N K t then mult E (tree_enc hO hN hP hE h).choose else fun _ => 0,
    fun t ht => ?_, fun s t hs ht tps => ?_⟩
  · simp only [dite_eq_left ht]
    exact (tree_enc hO hN hP hE ht).choose_spec.2.2
  obtain ⟨c1, e1⟩ := (tree_enc hO hN hP hE hs).choose_spec
  obtain ⟨c2, e2⟩ := (tree_enc hO hN hP hE ht).choose_spec
  obtain ⟨_, n, hn⟩ := enc_equal hO hN hP hQ h12 hE (tps := tps) c1 c2 e1 e2
  refine ⟨n, Inox.FMono.fcall_sound (Eq.trans (hn n (Int.le_refl n)) ?_)⟩
  simp only [dite_eq_left hs, dite_eq_left ht]

/-- The laws of an equivalence, of the function `f` of the program on the values of `R`: it gives
a Boolean on any two of them, with some fuel, and is reflexive, symmetric and transitive. -/
structure Equivalence (O : Oracle) (P : Program) (f : Id) (tps : List Ty) (R : Value → Prop) :
    Prop where
  total : ∀ x y, R x → R y → ∃ n b, call O P false n f tps [] [x, y] = .Ok (.BoolV b)
  refl : ∀ x, R x → ∃ n, call O P false n f tps [] [x, x] = .Ok (.BoolV true)
  symm : ∀ x y n, R x → R y → call O P false n f tps [] [x, y] = .Ok (.BoolV true) →
    ∃ m, call O P false m f tps [] [y, x] = .Ok (.BoolV true)
  trans : ∀ x y z n n', R x → R y → R z →
    call O P false n f tps [] [x, y] = .Ok (.BoolV true) →
    call O P false n' f tps [] [y, z] = .Ok (.BoolV true) →
      ∃ m, call O P false m f tps [] [x, z] = .Ok (.BoolV true)

open Classical in
/-- The equality of the encoder of bags is an equivalence on its trees. -/
theorem equals_equivalence (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) (tps : List Ty) :
    Equivalence O P eq tps (Tree N K) := by
  obtain ⟨m, -, hm⟩ := tree_equal hO hN hP hQ h12 hE
  have holds : ∀ {x y}, Tree N K x → Tree N K y → (∀ w, K w → m x w = m y w) →
      ∃ n, call O P false n eq tps [] [x, y] = .Ok (.BoolV true) := fun {x y} hx hy h => by
    obtain ⟨n, hn⟩ := hm x y hx hy tps
    exact ⟨n, by rw [hn, decide_eq_true h]⟩
  have same : ∀ {x y n}, Tree N K x → Tree N K y →
      call O P false n eq tps [] [x, y] = .Ok (.BoolV true) → ∀ w, K w → m x w = m y w :=
    fun {x y n} hx hy h => by
      obtain ⟨n', hn⟩ := hm x y hx hy tps
      have e := call_det hO (g := false) (P := P) (f := eq) (tps := tps) (tenv := [])
        (vs := [x, y]) (n := n) (m := n') (by rw [h]; nofun) (by rw [hn]; nofun)
      rw [h, hn] at e
      simpa using e
  exact {
    total := fun x y hx hy => by
      obtain ⟨n, hn⟩ := hm x y hx hy tps
      exact ⟨n, _, hn⟩
    refl := fun x hx => holds hx hx fun _ _ => rfl
    symm := fun x y n hx hy h => holds hy hx fun w hw => (same hx hy h w hw).symm
    trans := fun x y z n n' hx hy hz h h' =>
      holds hx hz fun w hw => (same hx hy h w hw).trans (same hy hz h' w hw) }

open Classical in
/-- `equals` gives `true` exactly where the trees give each element the same multiplicity. -/
theorem equals_iff (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) (tps : List Ty) :
    ∃ m : Value → Value → Int,
      (∀ t, Tree N K t → ∃ d, ∀ w, K w → Mult O P N t w d (m t w)) ∧
      ∀ s t, Tree N K s → Tree N K t →
        ((∃ n, call O P false n eq tps [] [s, t] = .Ok (.BoolV true)) ↔
          ∀ w, K w → m s w = m t w) := by
  obtain ⟨m, hd, hm⟩ := tree_equal hO hN hP hQ h12 hE
  refine ⟨m, hd, fun s t hs ht => ?_⟩
  obtain ⟨n', hn⟩ := hm s t hs ht tps
  constructor
  · rintro ⟨n, h⟩
    have e := call_det hO (by rw [h]; nofun) (by rw [hn]; nofun)
    rw [h, hn] at e
    simpa using e
  · intro h
    exact ⟨n', by rw [hn, decide_eq_true h]⟩

/-- `get` gives an element the same multiplicity in two trees that are equal. -/
theorem get_congr (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) {tps tps' : List Ty}
    {tenv : List TypeBinding} {s t w : Value} {n : Int} (hs : Tree N K s) (ht : Tree N K t)
    (hw : K w) (h : call O P false n eq tps [] [s, t] = .Ok (.BoolV true)) :
    ∃ k m, call O P false m N.get tps' tenv [w, s] = .Ok (.IntV k) ∧
      call O P false m N.get tps' tenv [w, t] = .Ok (.IntV k) := by
  obtain ⟨m, hd, hm⟩ := equals_iff hO hN hP hQ h12 hE tps
  have e := (hm s t hs ht).1 ⟨n, h⟩ w hw
  obtain ⟨d1, h1⟩ := hd s hs
  obtain ⟨d2, h2⟩ := hd t ht
  refine ⟨m s w, max d1 d2 + 1, Inox.FMono.fcall_sound
    (get_eval hO hN hP (h1 w hw) _ tps' tenv (by omega)), ?_⟩
  rw [e]
  exact Inox.FMono.fcall_sound (get_eval hO hN hP (h2 w hw) _ tps' tenv (by omega))

/-- The nodes of an operation on trees that are equal are equal. -/
theorem node_congr (hO : O.Sound) (hN : N.Distinct) (hP : HasBags N P) {eq b1 b2 : Id}
    (hQ : HasEquals N eq b1 b2 P) (h12 : b1 ≠ b2) (hE : KeyEq O P K E) {tps ts ts' : List Ty}
    {op : Int} {a a' b b' : Value} {n n' : Int} (ha : Tree N K a) (ha' : Tree N K a')
    (hb : Tree N K b) (hb' : Tree N K b')
    (h : call O P false n eq tps [] [a, a'] = .Ok (.BoolV true))
    (h' : call O P false n' eq tps [] [b, b'] = .Ok (.BoolV true)) :
    ∃ m, call O P false m eq tps []
      [.ADTV N.node ts [.IntV op, a, b], .ADTV N.node ts' [.IntV op, a', b']] =
        .Ok (.BoolV true) := by
  obtain ⟨m, hd, hm⟩ := equals_iff hO hN hP hQ h12 hE tps
  have mult_node : ∀ {ts a b}, Tree N K a → Tree N K b → ∀ w, K w →
      m (.ADTV N.node ts [.IntV op, a, b]) w = combine op (m a w) (m b w) :=
    fun {ts a b} ha hb w hw => by
      obtain ⟨_, h0⟩ := hd _ (.node ts op a b ha hb)
      obtain ⟨_, h1⟩ := hd a ha
      obtain ⟨_, h2⟩ := hd b hb
      exact mult_func hO hN hP (h0 w hw) (.node ts op a b w _ _ _ _ (h1 w hw) (h2 w hw))
  refine (hm _ _ (.node ts op a b ha hb) (.node ts' op a' b' ha' hb')).2 fun w hw => ?_
  rw [mult_node ha hb w hw, mult_node ha' hb' w hw, (hm a a' ha ha').1 ⟨n, h⟩ w hw,
    (hm b b' hb hb').1 ⟨n', h'⟩ w hw]

/-! ## The trees of the encoder's datatype -/

/-- The datatype of the trees has the three constructors of the encoder only. -/
def OnlyTrees (N : Names) : Program → Prop
  | .Program _ cs _ _ _ _ => ∀ c k fs, lookup_ctor cs c = .Ok (.Constructor k N.bag fs) →
      c = N.node ∨ c = N.elem ∨ c = N.leaf

/-- The invariant gives whether the multiplicity of an `Elem` is zero or more. -/
theorem inv_elem {inv bi : Id} (qa : Question → Bool) (hP : HasBags N P) (hS : HasSort N inv bi P)
    (hN : N.Distinct) (tps tps' : List Ty) (tenv : List TypeBinding) (k : Value) (n : Int) :
    call_with O qa P true 1 inv tps tenv [.ADTV N.elem tps' [k, .IntV n]] =
      .Ok (.BoolV (decide (0 ≤ n))) := by
  cases P with
  | Program fs cs ss is eqs _ =>
  obtain ⟨⟨_, _, hinv⟩, -, -⟩ := hS
  obtain ⟨-, -, helem⟩ := hP
  rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hinv, bind_all, invBody]
  by_cases hn : 0 ≤ n
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field,
      hN.key_value, arith_le, arith_lt, hn, Int.not_lt.2 hn]
  · simp [eval_with, eval_or_with, eval_bool_with, lookup_var, env_vars, helem, select_field,
      hN.key_value, arith_le, arith_lt, hn, Int.not_le.1 hn]

/-- The values of the type parameter of the datatype, in the type environments that its fields are
typed in, are those of `A` in `tys`. -/
inductive Under (N : Names) (tys : List TypeBinding) (A : Ty) : List TypeBinding → Ty → Prop where
  | base : Under N tys A tys A
  | step {tys' : List TypeBinding} {B : Ty} (h : Under N tys A tys' B) :
      Under N tys A (bind_types [N.T] [B] tys') (.TypeParameter N.T)

/-- A value of such a type is a value of `A`. -/
theorem under_has_type (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {tys : List TypeBinding}
    {A : Ty} {tys' : List TypeBinding} {B : Ty} (h : Under N tys A tys' B) :
    ∀ {v : Value}, O.has_type P (.Env tys' []) v B = true →
      O.has_type P (.Env tys []) v A = true := by
  induction h with
  | base => exact id
  | step _ ih =>
    intro v hv
    rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) hv)] at hv
    simp only [bind_types, env_types, lookup_type] at hv
    exact ih hv

/-- A value of a datatype is a constructor. -/
theorem adt_of_typed (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {env : Env} {t : Value}
    {s : Id} {args : List Ty} (h : O.has_type P env t (.ADTType s args) = true) :
    ∃ c tps vs, t = .ADTV c tps vs := by
  rw [(hT.so hO).has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h
  cases t <;> simp at h ⊢

/-- What a value of the encoder's datatype of trees is: a constructor of the encoder, whose
subtrees are of the datatype, whose element is of `A` and whose multiplicity is zero or more. -/
theorem typed_step (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') (hN : N.Distinct)
    {inv bi : Id} (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P)
    {tys : List TypeBinding} {A : Ty} {t : Value} {tys' : List TypeBinding} {B : Ty}
    {bs : List Binding} (hu : Under N tys A tys' B)
    (h : O.has_type P (.Env tys' bs) t (.ADTType N.bag [B]) = true) :
    (∃ tps, t = .ADTV N.leaf tps []) ∨
    (∃ tps v n, t = .ADTV N.elem tps [v, .IntV n] ∧ O.has_type P (.Env tys []) v A = true ∧ 0 ≤ n) ∨
    ∃ tps op a b bs1 bs2, t = .ADTV N.node tps [.IntV op, a, b] ∧
      O.has_type P (.Env (bind_types [N.T] [B] tys') bs1) a
        (.ADTType N.bag [.TypeParameter N.T]) = true ∧
      O.has_type P (.Env (bind_types [N.T] [B] tys') bs2) b
        (.ADTType N.bag [.TypeParameter N.T]) = true := by
  obtain ⟨c, tps, vs, rfl⟩ := adt_of_typed hO hT h
  have hSo := hT.so hO
  have params : ∀ {env x T ps v vs}, O.params_have_types P env (v :: vs) (.Param x T :: ps) = true →
      O.has_type P env v T = true ∧ O.params_have_types P (env_bind env x v) vs ps = true := by
    intro env x T ps v vs hp
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hp)] at hp
    simpa using hp
  have none : ∀ {env v vs}, O.params_have_types P env (v :: vs) [] ≠ true := by
    intro env v vs hp
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hp)] at hp
    simp at hp
  have some : ∀ {env p ps}, O.params_have_types P env [] (p :: ps) ≠ true := by
    intro env p ps hp
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hp)] at hp
    simp at hp
  have int : ∀ {env v}, O.has_type P env v .IntegerType = true → ∃ n, v = .IntV n := by
    intro env v hv
    rw [hSo.has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) hv)] at hv
    cases v <;> simp [prim_has_type] at hv ⊢
  have tparam : ∀ {bs v}, O.has_type P (.Env (bind_types [N.T] [B] tys') bs) v
      (.TypeParameter N.T) = true → O.has_type P (.Env tys []) v A = true := by
    intro bs v hv
    rw [hSo.has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) hv)] at hv
    simp only [bind_types, env_types, lookup_type] at hv
    exact under_has_type hO hT hu hv
  rw [hSo.has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h
  cases P with
  | Program fs cs ss is eqs ft =>
  have hP' := hP
  have hS' := hS
  obtain ⟨-, hnode, helem⟩ := hP'
  obtain ⟨-, hsort, hleaf⟩ := hS'
  simp only [hsort, env_types] at h
  split at h
  · next k s2 fields hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, -⟩, hps, hi⟩ := h
    subst hs
    rcases hC c k fields hc with rfl | rfl | rfl
    · rw [hnode] at hc
      cases hc
      match vs, hps with
      | [v1, v2, v3], hps =>
        obtain ⟨h1, hps⟩ := params hps
        obtain ⟨h2, hps⟩ := params hps
        obtain ⟨h3, -⟩ := params hps
        obtain ⟨op, rfl⟩ := int h1
        exact .inr (.inr ⟨tps, op, v2, v3, _, _, rfl, h2, h3⟩)
      | [], hps => exact absurd hps some
      | [_], hps => exact absurd (params hps).2 some
      | [_, _], hps => exact absurd (params (params hps).2).2 some
      | _ :: _ :: _ :: _ :: _, hps => exact absurd (params (params (params hps).2).2).2 none
    · rw [helem] at hc
      cases hc
      match vs, hps with
      | [v1, v2], hps =>
        obtain ⟨h1, hps⟩ := params hps
        obtain ⟨h2, -⟩ := params hps
        obtain ⟨n, rfl⟩ := int h2
        refine .inr (.inl ⟨tps, v1, n, rfl, tparam h1, ?_⟩)
        rw [hSo.invariant_holds _ _ _ _ _ (hT.wf (q := .invariant_holds _ _ _ _ _) hi)] at hi
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hi
        obtain ⟨fuel, r, hr, hv⟩ := hi
        have e := inv_elem (O := O) O.answer hP hS hN [B] tps tys' v1 n
        rw [call_with_answer'] at e
        have e' := call_det hO (by rw [hr]; nofun) (by rw [e]; nofun)
        rw [hr, e] at e'
        cases e'
        simpa [value_holds] using hv
      | [], hps => exact absurd hps some
      | [_], hps => exact absurd (params hps).2 some
      | _ :: _ :: _ :: _, hps => exact absurd (params (params hps).2).2 none
    · rw [hleaf] at hc
      cases hc
      match vs, hps with
      | [], _ => exact .inl ⟨tps, rfl⟩
      | _ :: _, hps => exact absurd hps none
  · simp at h

/-- A value of the encoder's datatype of trees, of the elements of the type `A`, is a tree of the
values of `A`. -/
theorem tree_of_typed (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') (hN : N.Distinct)
    {inv bi : Id} (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P)
    {tys : List TypeBinding} {A : Ty} (t : Value) {tys' : List TypeBinding} {B : Ty}
    {bs : List Binding} (hu : Under N tys A tys' B)
    (h : O.has_type P (.Env tys' bs) t (.ADTType N.bag [B]) = true) :
    Tree N (fun v => O.has_type P (.Env tys []) v A = true) t := by
  rcases typed_step hO hT hN hP hS hC hu h with
    ⟨tps, rfl⟩ | ⟨tps, v, n, rfl, hv, hn⟩ | ⟨tps, op, a, b, _, _, rfl, h1, h2⟩
  · exact .leaf tps
  · exact .elem tps v n hv hn
  · exact .node tps op a b (tree_of_typed hO hT hN hP hS hC a (.step hu) h1)
      (tree_of_typed hO hT hN hP hS hC b (.step hu) h2)
termination_by sizeOf t

end

end Inox.Bags
