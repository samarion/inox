/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.PathTy
import Inox.Joined.Applications

/-!
# The unfolded typings that the query assumes

The solver assumes the typing of the variables of the input. That of a set is unfolded: a set is empty,
or has an element and a rest, which the query names by variables of its own, and whose typings it
assumes in turn. The typings of other types are calls of functions that nothing defines
(typing symbols).

`dropTypings` removes these assumptions from a constraint of the query, and `dropTypings_sound` says that
the constraint holds where it does without them, given values of the variables of the elements and of the
rests that are ones of the sets (`SetParts`). `setParts_exist` gives such values, from those of the
other variables of the query (`setPartsOk`), so that a model of the query without the unfolded typings
is one of the query. None of this depends on what the values of the variables come from.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered

/-! ## Sets of values that are compared by keys -/

section
variable {O : Oracle} {P : Program} {m : Int} {β : Type} {κ : Value → β} {L : Value → Prop}

/-- The values of `L` have no function values, and the semantics compares them by their keys `κ`. -/
structure KeyEq (O : Oracle) (P : Program) (m : Int) (κ : Value → β) (L : Value → Prop) : Prop where
  noFn : ∀ a, L a → contains_function a = false
  eq : ∀ a b, L a → L b → ∃ c, O.value_eq P m a b = .Ok c ∧ (c = true ↔ κ a = κ b)

theorem KeyEq.contains (hO : O.Sound) (hK : KeyEq O P m κ L) {v : Value} (hv : L v) :
    ∀ {xs : List Value}, (∀ x ∈ xs, L x) →
      ∃ c, O.set_contains P m xs v = .Ok c ∧ (c = true ↔ κ v ∈ xs.map κ)
  | [], _ => ⟨false, by rw [hO.set_contains], by simp⟩
  | x :: xs, h => by
    obtain ⟨c, hc, hk⟩ := hK.eq x v (h x (.head _)) hv
    rw [hO.set_contains]
    simp only [hc]
    cases c with
    | true => exact ⟨true, by simp, by simp [hk.mp rfl]⟩
    | false =>
      obtain ⟨c', hc', hk'⟩ := KeyEq.contains hO hK hv fun y hy => h y (.tail _ hy)
      have : κ v ≠ κ x := fun e => by simpa using hk.mpr e.symm
      exact ⟨c', by simpa using hc', by simp [hk', this]⟩

theorem KeyEq.insert (hO : O.Sound) (hK : KeyEq O P m κ L) {v : Value} (hv : L v) {xs : List Value}
    (h : ∀ x ∈ xs, L x) : ∃ ys, set_insert O P m xs v = .Ok ys ∧ (∀ y ∈ ys, L y) ∧
      ∀ k, k ∈ ys.map κ ↔ k = κ v ∨ k ∈ xs.map κ := by
  obtain ⟨c, hc, hk⟩ := KeyEq.contains hO hK hv h
  unfold set_insert
  simp only [hK.noFn v hv, Inox.without_functions_eq fun x hx => hK.noFn x (h x hx), hc,
    Bool.false_eq_true, dite_false]
  cases c with
  | true =>
    refine ⟨xs, by simp, h, fun k => ⟨.inr, ?_⟩⟩
    rintro (rfl | h)
    · exact hk.mp rfl
    · exact h
  | false =>
    refine ⟨v :: xs, by simp, fun y hy => ?_, fun k => by simp⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact h y hy

theorem KeyEq.insertAll (hO : O.Sound) (hK : KeyEq O P m κ L) :
    ∀ {vs xs : List Value}, (∀ x ∈ vs, L x) → (∀ x ∈ xs, L x) →
      ∃ ys, set_insert_all O P m xs vs = .Ok ys ∧ (∀ y ∈ ys, L y) ∧
        ∀ k, k ∈ ys.map κ ↔ k ∈ vs.map κ ∨ k ∈ xs.map κ
  | [], xs, _, h => ⟨xs, by rw [set_insert_all], h, by simp⟩
  | v :: vs, xs, hv, h => by
    obtain ⟨ys, h1, h2, h3⟩ := KeyEq.insert hO hK (hv v (.head _)) h
    obtain ⟨zs, g1, g2, g3⟩ := KeyEq.insertAll hO hK (fun x hx => hv x (.tail _ hx)) h2
    refine ⟨zs, by rw [set_insert_all, h1]; exact g1, g2, fun k => ?_⟩
    rw [g3, h3, List.map_cons, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h)⟩

theorem KeyEq.subset (hO : O.Sound) (hK : KeyEq O P m κ L) {ys : List Value} (hy : ∀ y ∈ ys, L y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, L x) →
      ∃ c, O.subset P m xs ys = .Ok c ∧ (c = true ↔ ∀ k ∈ xs.map κ, k ∈ ys.map κ)
  | [], _ => ⟨true, by rw [hO.subset], by simp⟩
  | x :: xs, h => by
    obtain ⟨c, hc, hk⟩ := KeyEq.contains hO hK (h x (.head _)) hy
    rw [hO.subset]
    simp only [hc]
    cases c with
    | false => exact ⟨false, by simp, iff_of_false (by simp) fun h =>
      absurd (hk.mpr (h _ (.head _))) (by simp)⟩
    | true =>
      obtain ⟨c', hc', hk'⟩ := KeyEq.subset hO hK hy fun y hy => h y (.tail _ hy)
      refine ⟨c', by simpa using hc', ?_⟩
      rw [hk', List.map_cons, List.forall_mem_cons]
      exact ⟨fun h => ⟨hk.mp rfl, h⟩, And.right⟩

/-- Sets are equal where they have the same keys. -/
theorem KeyEq.set (hO : O.Sound) (hK : KeyEq O P m κ L) {A B : Ty} {xs ys : List Value}
    (hx : ∀ x ∈ xs, L x) (hy : ∀ y ∈ ys, L y) : ∃ c, O.value_eq P m (.SetV A xs) (.SetV B ys) = .Ok c ∧
      (c = true ↔ ∀ k, k ∈ xs.map κ ↔ k ∈ ys.map κ) := by
  obtain ⟨c, hc, hk⟩ := KeyEq.subset hO hK hy hx
  obtain ⟨c', hc', hk'⟩ := KeyEq.subset hO hK hx hy
  rw [hO.value_eq]
  simp only [hc, hc']
  cases c with
  | false =>
    exact ⟨false, by simp, iff_of_false (by simp) fun h => by simpa using hk.mpr fun k => (h k).mp⟩
  | true =>
    refine ⟨c', by simp, hk'.trans ⟨fun h k => ⟨hk.mp rfl k, h k⟩, fun h k => (h k).mpr⟩⟩

/-- **The unfolded typing of a set** `q` holds where the set is empty, or where its element `e` and its rest
`rest` are the first of its elements and the set of the others and what `b` states of these holds. -/
theorem setUnfold_eval {A : Asm} {G : Graph} (hO : O.Sound) (hK : KeyEq O P m κ L) {bs : List Binding}
    {q e rest : Id} {B0 B1 : Ty} {b : Expr} {B : Ty} {xs : List Value}
    (hq : lookup_var bs q = .Ok (.SetV B xs)) (hL : ∀ x ∈ xs, L x)
    (hne : xs ≠ [] → ∃ x xs' B', xs = x :: xs' ∧ lookup_var bs e = .Ok x ∧
      lookup_var bs rest = .Ok (.SetV B' xs') ∧ fevalA A G O P m (.Env [] bs) b = .Ok (.BoolV true)) :
    feval_boolA A G O P m (.Env [] bs) (.IfExpr (.Equals (.Variable q) (.FiniteSet [] B0))
      (.BooleanLiteral true) (.Assume (.Equals (.Variable q)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest))) b)) = .Ok true := by
  have hV : ∀ y, fevalA A G O P m (.Env [] bs) (.Variable y) = lookup_var bs y := fun y => by
    rw [fevalA]; rfl
  have hF : ∀ B, fevalA A G O P m (.Env [] bs) (.FiniteSet [] B) = .Ok (.SetV (O.resolve [] B) []) :=
    fun B => by rw [fevalA]; simp [feval_listA, set_insert_all, env_types]
  have hEq : ∀ l r a c, fevalA A G O P m (.Env [] bs) l = .Ok a →
      fevalA A G O P m (.Env [] bs) r = .Ok c →
      fevalA A G O P m (.Env [] bs) (.Equals l r) = (match O.value_eq P m a c with
        | .Ok s => .Ok (.BoolV s) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel) := by
    intro l r a c hl hr
    rw [fevalA, hl, hr]
    rfl
  have hc0 := hEq _ _ _ _ (by rw [hV]; exact hq) (hF B0)
  obtain ⟨c, hc, hk⟩ := hK.set hO (A := B) (B := O.resolve [] B0) hL (ys := []) (by simp)
  rw [hc] at hc0
  cases xs with
  | nil =>
    obtain rfl : c = true := hk.mpr (by simp)
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp [fevalA]
  | cons x0 xs0 =>
    obtain ⟨x, xs, B', he0, he, hr, hb⟩ := hne (by simp)
    obtain ⟨rfl, rfl⟩ := List.cons.inj he0
    have hcf : c = false := Bool.eq_false_iff.mpr fun h => by
      have := (hk.mp h (κ x0)).mp (.head _)
      cases this
    subst hcf
    obtain ⟨ks, h1, h2, h3⟩ := hK.insert hO (hL x0 (.head _)) (xs := []) (by simp)
    obtain ⟨ks2, g1, g2, g3⟩ := hK.insertAll hO (fun y hy => hL y (.tail _ hy)) h2
    have hadd : feval_setA A G O P m (.Env [] bs) (.SetAdd (.FiniteSet [] B1) (.Variable e)) =
        .Ok (.SetV (O.resolve [] B1) ks) := by
      rw [feval_setA, fevalA, feval_setA, hF, hV, he]
      dsimp only [set_elems]
      rw [h1]
      rfl
    have hun : fevalA A G O P m (.Env [] bs)
        (.SetUnion (.SetAdd (.FiniteSet [] B1) (.Variable e)) (.Variable rest)) =
        .Ok (.SetV (O.resolve [] B1) ks2) := by
      rw [fevalA, hadd, feval_setA, hV, hr]
      dsimp only [set_elems]
      rw [g1]
      rfl
    have hc1 := hEq _ _ _ _ (by rw [hV]; exact hq) hun
    obtain ⟨c', hc', hk'⟩ := hK.set hO (A := B) (B := O.resolve [] B1) hL g2
    obtain rfl : c' = true := hk'.mpr fun k => by
      rw [g3, h3]
      simp only [List.map_cons, List.mem_cons, List.map_nil, List.not_mem_nil, or_false]
      exact or_comm
    rw [hc'] at hc1
    rw [feval_boolA, fevalA, feval_boolA, hc0]
    simp only [Bool.false_eq_true, dite_false]
    rw [fevalA, feval_boolA, hc1]
    simp [hb]

end

/-! ## The assumptions of typings -/

/-- The parts of the unfolded typings of the sets of the query: the variable of each set, with those of
its element and of its rest. -/
def setPartsOf (qs : List Expr) : List (Id × Id × Id) := (qs.flatMap (sdOf 8)).eraseDups

/-- The type of `e`, which is one of the variables `Γ`, or a component of a tuple or a field in one: of a
constructor that is the only one of its datatype, or that `K` says that the value is of. -/
def varPart (D : List Data) (Γ : List (Id × Ty)) (K : List (Expr × Id)) : Expr → Option Ty
  | .Variable y => Γ.lookup y
  | .ADTSelector a x => match findSel D x, varPart D Γ K a with
    | some (d, i, _, T), some (.ADTType s []) =>
      if d.name == s && (d.ctors.length == 1 || K.any fun p => Inox.Lowered.exprEq 0 p.1 a &&
        ((findCtor D p.2).any fun q => q.2.1 == i)) then some T else none
    | _, _ => none
  | .TupleSelect a i => match varPart D Γ K a with
    | some (.TupleType Ts) => if 1 ≤ i then Ts[(i - 1).toNat]? else none
    | _ => none
  | _ => none

/-- `c` states nothing of the values of the variables `Γ`, where `K` holds: it is `true`, an equality of a part
of a variable (`varPart`) with itself, or the call at such a part of a function of `ts`, which are ones that are
`true`. -/
def typingAtom (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (K : List (Expr × Id)) : Expr → Bool
  | .BooleanLiteral b => b
  | .Equals a b =>
    Inox.Lowered.exprEq 0 a b && ((varPart D Γ K a).bind (kind D)).any (·.isFoD (foNames D))
  | .FunctionInvocation g [] [a] => ts.contains g && (varPart D Γ K a).isSome
  | _ => false

/-- `c` is a typing of the variables `Γ`, where `K` holds and within `n` unfoldings of the typings of the sets
of `sd`: a conjunction of ones of `typingAtom`, of ones of the fields of a constructor, where the value is of
it, and of unfolded ones of sets. -/
def isTyping (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (sd : List (Id × Id × Id)) :
    Nat → List (Expr × Id) → Expr → Bool
  | 0, _, _ => false
  | n + 1, K, c => (conjsOf c).all fun c => typingAtom D Γ ts K c || match c with
    | .IfExpr (.Equals (.Variable q) (.FiniteSet [] _)) (.BooleanLiteral true)
        (.Assume (.Equals (.Variable q') (.SetUnion (.SetAdd (.FiniteSet [] _) (.Variable e))
          (.Variable rest))) b) => q' == q && sd.contains (q, e, rest) && isTyping D Γ ts sd n K b
    | .IfExpr (.BooleanLiteral true) a _ => isTyping D Γ ts sd n K a
    | .IfExpr (.IsConstructor a k) b b' => (varPart D Γ K a).any (fun | .ADTType _ [] => true | _ => false) &&
        isTyping D Γ ts sd n ((a, k) :: K) b && isTyping D Γ ts sd n K b'
    | _ => false

/-- The constraint `q` of the query without the typings that it assumes. -/
def dropTypings (D : List Data) (Γ : List (Id × Ty)) (ts : List Id) (sd : List (Id × Id × Id)) :
    Expr → Expr
  | .Assume a b => if isTyping D Γ ts sd 10 [] a then dropTypings D Γ ts sd b else .Assume a b
  | q => q

/-- The variables of the element and of the rest of each set of `sd` have its first element and the set of
the others as values, where it has some, and each set is one of values of a type that is compared by
SMT values. -/
def SetParts [FunTyping] (D : List Data) (lk : Id → Result Value) (sd : List (Id × Id × Id)) : Prop :=
  ∀ q e rest, (q, e, rest) ∈ sd → ∃ A B xs, EqTy D A ∧ lk q = .Ok (.SetV B xs) ∧
    (∀ x ∈ xs, HasV D x A) ∧ (xs ≠ [] → ∃ x xs' B', xs = x :: xs' ∧ lk e = .Ok x ∧
      lk rest = .Ok (.SetV B' xs'))

section
variable [FunTyping] {G : Graph} {O : Oracle} {P : Program} {D : List Data}

/-- The semantics compares the values of a type of `EqTy` by their SMT values. -/
theorem keyEq_hasV (hO : O.Sound) (hD : DataOk D) (hPD : ProgData D P) {A : Ty} (hE : EqTy D A) (m : Int) :
    KeyEq O P m (trV D) (HasV D · A) where
  noFn _ h := no_closure_hasV hE h
  eq _ _ ha hb := ⟨_, value_eq_hasV hD hO P hPD hE ha hb, by simp⟩

/-- The values of the expressions of `K` are of the constructors that it gives them. -/
def KnownCtors (G : Graph) (O : Oracle) (P : Program) (m : Int) (env : Env) (K : List (Expr × Id)) : Prop :=
  ∀ p ∈ K, ∃ vs, feval G O P m env p.1 = .Ok (.ADTV p.2 [] vs)

omit [FunTyping] in
theorem select_field_some : ∀ {fs : List (Id × Ty)} {vs : List Value} {x : Id}, vs.length = fs.length →
    x ∈ fs.map Prod.fst → ∃ v, select_field (fs.map fun f => Param.Param f.1 f.2) vs x = .Ok v
  | [], _, _, _, h => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | f :: fs, v :: vs, x, hl, h => by
    rw [List.map_cons, select_field]
    split
    · exact ⟨v, rfl⟩
    · next hx =>
      refine select_field_some (by simpa using hl) ((List.mem_cons.mp h).resolve_left fun h => hx ?_)
      simp [h]

/-- The parts of variables have values of their types. -/
theorem varPart_eval [G.Reads] (hD : DataOk D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {m : Int} {K : List (Expr × Id)} (hK : KnownCtors G O P m (.Env [] bs) K) :
    ∀ (e : Expr) {T : Ty}, varPart D Γ K e = some T →
      ∃ v, feval G O P m (.Env [] bs) e = .Ok v ∧ HasV D v T := by
  intro e
  fun_induction varPart D Γ K e with
  | case1 y =>
    intro T hT
    obtain ⟨v, hx, hv⟩ := bind_lookup_typed Γ vs bs hbs hvs y T hT
    exact ⟨v, by simp [fevalA, env_vars, hx], hv⟩
  | case2 a x d i j T s ha hx hc ih =>
    intro T' hT
    cases hT
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.any_eq_true, Option.any_eq_true] at hc
    obtain ⟨rfl, hc⟩ := hc
    obtain ⟨v, he, hv⟩ := ih ha
    obtain ⟨c', ws, d', i', fs', rfl, hc', hname, hws⟩ := hasV_data hv
    obtain ⟨hd', hi'⟩ := findCtor_spec hc'
    obtain ⟨hd, c, fs, hi, hj⟩ := findSel_spec hx
    obtain rfl : d' = d := data_eq_of_name hD.nodup hd' hd hname
    obtain rfl : i' = i := by
      rcases hc with hc | ⟨p, hp, hpa, q, hq, hqi⟩
      · have h1 := (List.getElem?_eq_some_iff.mp hi).1
        have h2 := (List.getElem?_eq_some_iff.mp hi').1
        omega
      · obtain ⟨us, hus⟩ := hK p hp
        rw [Inox.Lowered.exprEq_eq _ _ _ hpa, he] at hus
        cases hus
        rw [hc'] at hq
        cases hq
        exact hqi
    simp only [hi, Option.some.injEq, Prod.mk.injEq] at hi'
    obtain ⟨rfl, rfl⟩ := hi'
    have hl : ws.length = fs.length := by simpa using hws.length_eq
    obtain ⟨w, hw⟩ := select_field_some hl (List.mem_map_of_mem (List.mem_of_getElem? hj))
    obtain ⟨j', T', hj', hwj⟩ := select_field_spec fs ws hw
    have hfs := findSel_of hD hd hi hj'
    rw [hx] at hfs
    cases hfs
    refine ⟨w, ?_, Inox.Bridge.forall₂_getElem? hws hwj (by simp [hj'])⟩
    cases P with
    | Program fns cs ss is eq _ =>
    obtain ⟨⟨ps, hlc, hps⟩, _⟩ := hPD.1 _ _ _ _ hc'
    rw [fevalA, he]
    simp only [hlc, Graph.Reads.sel]
    rw [select_field_params hps]
    exact hw
  | case5 a i Ts ha hi ih =>
    intro T hT
    obtain ⟨v, he, hv⟩ := ih ha
    obtain ⟨ws, rfl, hws⟩ := hasV_tuple hv
    have hl := hws.length_eq
    have hj := (List.getElem?_eq_some_iff.mp hT).1
    have hw : ws[(i - 1).toNat]? = some ws[(i - 1).toNat] := List.getElem?_eq_getElem (by omega)
    have hn := nth_succ_of_getElem? ws _ _ hw
    rw [show (1 : Int) + ((i - 1).toNat : Int) = i by omega] at hn
    refine ⟨_, ?_, Inox.Bridge.forall₂_getElem? hws hw hT⟩
    rw [fevalA, he]
    exact hn
  | _ => intro T h; cases h

theorem typingAtom_eval [G.Reads] (hO : O.Sound) (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} {m : Int} (hts : ∀ g ∈ ts, ∀ v, fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {K : List (Expr × Id)} (hK : KnownCtors G O P m (.Env [] bs) K)
    {c : Expr} (h : typingAtom D Γ ts K c = true) :
    feval_bool G O P m (.Env [] bs) c = .Ok true := by
  unfold typingAtom at h
  split at h
  · subst h; simp [feval_boolA, fevalA]
  · next a b =>
    simp only [Bool.and_eq_true, Option.any_eq_true, Option.bind_eq_some_iff] at h
    obtain ⟨hab, k, ⟨T, hT, hk⟩, hfo⟩ := h
    obtain rfl := Inox.Lowered.exprEq_eq _ _ _ hab
    obtain ⟨v, hx, hv⟩ := varPart_eval hD hPD hvs hbs hK a hT
    have he := feval_equals_ok hx hx
    rw [value_eq_hasV hD hO P hPD (eqTy_of_kind hF hk hfo) hv hv] at he
    rw [feval_boolA, he]
    simp
  · next g a =>
    simp only [Bool.and_eq_true, List.contains_iff_mem, Option.isSome_iff_exists] at h
    obtain ⟨hg, T, hT⟩ := h
    obtain ⟨v, hx, -⟩ := varPart_eval hD hPD hvs hbs hK a hT
    rw [feval_boolA, fevalA]
    simp only [feval_listA, hx, env_types]
    rw [hts g hg v]
  · cases h

/-- The typings hold of the values of the parts of the sets. -/
theorem isTyping_eval [G.Reads] (hO : O.Sound) (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} {m : Int} (hts : ∀ g ∈ ts, ∀ v, fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {sd : List (Id × Id × Id)} (hsd : SetParts D (lookup_var bs) sd) :
    ∀ (n : Nat) {K : List (Expr × Id)} {c : Expr}, KnownCtors G O P m (.Env [] bs) K →
      isTyping D Γ ts sd n K c = true → feval_bool G O P m (.Env [] bs) c = .Ok true
  | 0, _, _, _, h => by simp [isTyping] at h
  | n + 1, K, c, hK, h => by
    have ih := fun {K c} => isTyping_eval hO hD hF hPD hvs hbs hts hsd n (K := K) (c := c)
    simp only [isTyping, List.all_eq_true, Bool.or_eq_true] at h
    have key : ∀ c' ∈ conjsOf c, feval_bool G O P m (.Env [] bs) c' = .Ok true := by
      intro c' hc'
      rcases h c' hc' with h | h
      · exact typingAtom_eval hO hD hF hPD hvs hbs hts hK h
      · split at h
        · next q _ q' _ e rest b =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
          obtain ⟨⟨rfl, hm⟩, hb⟩ := h
          obtain ⟨A, B, xs, hE, hq, hxs, hne⟩ := hsd _ _ _ hm
          refine setUnfold_eval hO (keyEq_hasV hO hD hPD hE m) hq hxs fun hn => ?_
          obtain ⟨x, xs', B', h1, h2, h3⟩ := hne hn
          exact ⟨x, xs', B', h1, h2, h3, fevalA_of_boolA (ih hK hb)⟩
        · next a _ _ =>
          have h := fevalA_of_boolA (ih hK h)
          rw [feval_boolA, fevalA]
          simp [feval_boolA, fevalA, h]
        · next a k b b' =>
          simp only [Bool.and_eq_true, Option.any_eq_true] at h
          obtain ⟨⟨⟨T, hT, hT'⟩, hb⟩, hb'⟩ := h
          split at hT'
          · next s =>
            obtain ⟨v, he, hv⟩ := varPart_eval hD hPD hvs hbs hK a hT
            obtain ⟨c', ws, -, -, -, rfl, -⟩ := hasV_data hv
            have hi : feval_bool G O P m (.Env [] bs) (.IsConstructor a k) = .Ok (decide (k = c')) := by
              simp [feval_boolA, fevalA, he]
            by_cases hk : k = c'
            · subst hk
              have h := fevalA_of_boolA (ih (K := (a, k) :: K) (fun p hp => by
                rcases List.mem_cons.mp hp with rfl | hp
                · exact ⟨ws, he⟩
                · exact hK p hp) hb)
              rw [feval_boolA, fevalA, hi]
              simp [h]
            · have h := fevalA_of_boolA (ih hK hb')
              rw [feval_boolA, fevalA, hi]
              simp [h, hk]
          · cases hT'
        · cases h
    by_cases hA : ∃ cs, c = .And cs
    · obtain ⟨cs, rfl⟩ := hA
      have := feval_andA_true (n := m) (env := .Env [] bs) (cs := cs) key
      rw [feval_boolA, fevalA, this]
    · exact key c (by rw [conjsOf_not_and hA]; exact List.mem_singleton_self _)

/-- **A constraint of the query holds where it does without the typings that it assumes.** -/
theorem dropTypings_sound [G.Reads] (hO : O.Sound) (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Γ : List (Id × Ty)} {vs : List Value} {bs : List Binding}
    (hvs : List.Forall₂ (HasV D) vs (Γ.map Prod.snd)) (hbs : bind_all (Γ.map Prod.fst) vs = .Ok bs)
    {ts : List Id} {m : Int} (hts : ∀ g ∈ ts, ∀ v, fcall G O P m g [] [] [v] = .Ok (.BoolV true))
    {sd : List (Id × Id × Id)} (hsd : SetParts D (lookup_var bs) sd) : ∀ {q : Expr},
    feval G O P m (.Env [] bs) (dropTypings D Γ ts sd q) = .Ok (.BoolV true) →
      feval G O P m (.Env [] bs) q = .Ok (.BoolV true) := by
  intro q
  fun_induction dropTypings D Γ ts sd q with
  | case1 a b h ih =>
    intro hb
    rw [fevalA, isTyping_eval hO hD hF hPD hvs hbs hts hsd 10 (K := []) (fun p hp => by cases hp) h]
    simpa using ih hb
  | case2 => exact id
  | case3 => exact id

end

/-! ## Values of the parts of sets -/

/-- The variables of the parts `sd` are of the types of the elements and of the sets that they are parts
of, among `Γ`, where `ok` holds of the types of the elements, and each names a part of one set, whose
variable is of `known` or the rest of a set before it. -/
def setPartsOk (Γ : List (Id × Ty)) (ok : Ty → Bool) : List Id → List (Id × Id × Id) → Bool
  | _, [] => true
  | known, (q, e, rest) :: sd =>
    known.contains q && !known.contains e && !known.contains rest && e != rest &&
    (match Γ.lookup q with
      | some (.SetType A) => ok A && Γ.any (·.1 == e) && Γ.any (·.1 == rest) && Γ.all fun p =>
          (p.1 != e || tysEqB [p.2] [A]) && (p.1 != rest || tysEqB [p.2] [.SetType A])
      | _ => false) &&
    setPartsOk Γ ok (e :: rest :: known) sd

/-- The sets and the parts that `setPartsOk` accepts are of variables of `Γ`. -/
theorem setPartsOk_mem {Γ : List (Id × Ty)} {ok : Ty → Bool} : ∀ {sd : List (Id × Id × Id)} {known : List Id},
    setPartsOk Γ ok known sd = true → ∀ t ∈ sd, t.1 ∈ Γ.map Prod.fst ∧ t.2.1 ∈ Γ.map Prod.fst ∧
      t.2.2 ∈ Γ.map Prod.fst
  | [], _, _, _, h => by cases h
  | (q, e, rest) :: sd, known, hok, t, ht => by
    simp only [setPartsOk, Bool.and_eq_true] at hok
    obtain ⟨⟨-, h5⟩, h6⟩ := hok
    rcases List.mem_cons.mp ht with rfl | ht
    · split at h5
      · next A hA =>
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h5
        obtain ⟨⟨⟨-, p, hp, h1⟩, p', hp', h2⟩, -⟩ := h5
        exact ⟨List.mem_map_of_mem (Inox.Lowered.mem_of_lookup hA), h1 ▸ List.mem_map_of_mem hp,
          h2 ▸ List.mem_map_of_mem hp'⟩
      · cases h5
    · exact setPartsOk_mem h6 t ht

/-- The sets that `setPartsOk` accepts are of variables of types of sets. -/
theorem setPartsOk_set {Γ : List (Id × Ty)} {ok : Ty → Bool} : ∀ {sd : List (Id × Id × Id)} {known : List Id},
    setPartsOk Γ ok known sd = true → ∀ t ∈ sd, ∃ A, Γ.lookup t.1 = some (.SetType A)
  | [], _, _, _, h => by cases h
  | (q, e, rest) :: sd, known, hok, t, ht => by
    simp only [setPartsOk, Bool.and_eq_true] at hok
    obtain ⟨⟨-, h5⟩, h6⟩ := hok
    rcases List.mem_cons.mp ht with rfl | ht
    · split at h5
      · next A hA => exact ⟨A, hA⟩
      · cases h5
    · exact setPartsOk_set h6 t ht

/-- The parts of sets have values: the first elements of the sets and the others, and any where a set is
empty. `Good` holds of the values of the variables, at their types, and of the parts of the values that
it holds of. -/
theorem setParts_exist [FunTyping] {D : List Data} {Γ : List (Id × Ty)} {ok : Ty → Bool} {Good : Value → Ty → Prop}
    (hset : ∀ v A, ok A = true → Good v (.SetType A) → ∃ B xs, v = .SetV B xs ∧ EqTy D A ∧
      ∀ x ∈ xs, HasV D x A)
    (hcons : ∀ B x xs A, ok A = true → Good (.SetV B (x :: xs)) (.SetType A) →
      Good x A ∧ Good (.SetV B xs) (.SetType A))
    (hdflt : ∀ v A, ok A = true → Good v (.SetType A) → ∃ v, Good v A) :
    ∀ (sd : List (Id × Id × Id)) (known : List Id) (g0 : Id → Value),
      setPartsOk Γ ok known sd = true → (∀ y T, Γ.lookup y = some T → y ∈ known → Good (g0 y) T) →
      ∃ g : Id → Value, (∀ y ∈ known, g y = g0 y) ∧
        (∀ y, (∀ t ∈ sd, y ≠ t.2.1 ∧ y ≠ t.2.2) → g y = g0 y) ∧
        (∀ p ∈ Γ, (∃ t ∈ sd, p.1 = t.2.1 ∨ p.1 = t.2.2) → Good (g p.1) p.2) ∧
        SetParts D (fun y => .Ok (g y)) sd
  | [], known, g0, _, h => ⟨g0, fun _ _ => rfl, fun _ _ => rfl, fun p hp hk => by simp at hk,
      fun _ _ _ h => by cases h⟩
  | (q, e, rest) :: sd, known, g0, hok, h => by
    simp only [setPartsOk, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hok
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hok
    have h1 := List.contains_iff_mem.mp h1
    have h2 : e ∉ known := fun h => by rw [List.contains_iff_mem.mpr h] at h2; cases h2
    have h3 : rest ∉ known := fun h => by rw [List.contains_iff_mem.mpr h] at h3; cases h3
    split at h5
    · next A hA =>
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne] at h5
      obtain ⟨⟨⟨hA', -⟩, -⟩, hΓ⟩ := h5
      have hq := h _ _ hA h1
      obtain ⟨B, xs, hv, hE, hxs⟩ := hset _ _ hA' hq
      obtain ⟨ve, vr, hve, hvr, hne⟩ : ∃ ve vr, Good ve A ∧ Good vr (.SetType A) ∧
          (xs ≠ [] → ∃ x xs' B', xs = x :: xs' ∧ ve = x ∧ vr = .SetV B' xs') := by
        cases xs with
        | nil =>
          obtain ⟨v, hv'⟩ := hdflt _ A hA' hq
          exact ⟨v, _, hv', hq, fun h => absurd rfl h⟩
        | cons x xs =>
          rw [hv] at hq
          obtain ⟨g1, g2⟩ := hcons _ _ _ _ hA' hq
          exact ⟨x, _, g1, g2, fun _ => ⟨x, xs, B, rfl, rfl, rfl⟩⟩
      let g1 : Id → Value := fun y => if y = e then ve else if y = rest then vr else g0 y
      have hge : g1 e = ve := by simp [g1]
      have hgr : g1 rest = vr := by simp [g1, Ne.symm h4]
      have hgk : ∀ y ∈ known, g1 y = g0 y := fun y hy => by
        have a1 : y ≠ e := fun h => h2 (h ▸ hy)
        have a2 : y ≠ rest := fun h => h3 (h ▸ hy)
        simp [g1, a1, a2]
      have hpe : ∀ p ∈ Γ, p.1 = e → Good ve p.2 := fun p hp hk => by
        have := tysEqB_eq ((hΓ p hp).1.resolve_left fun h => h hk)
        simp only [List.cons.injEq, and_true] at this
        rw [this]; exact hve
      have hpr : ∀ p ∈ Γ, p.1 = rest → Good vr p.2 := fun p hp hk => by
        have := tysEqB_eq ((hΓ p hp).2.resolve_left fun h => h hk)
        simp only [List.cons.injEq, and_true] at this
        rw [this]; exact hvr
      obtain ⟨g, i1, i0, i2, i3⟩ := setParts_exist hset hcons hdflt sd (e :: rest :: known) g1 h6
        fun y T hT hk => by
          simp only [List.mem_cons] at hk
          rcases hk with rfl | rfl | hk
          · rw [hge]; exact hpe _ (Inox.Lowered.mem_of_lookup hT) rfl
          · rw [hgr]; exact hpr _ (Inox.Lowered.mem_of_lookup hT) rfl
          · rw [hgk _ hk]; exact h y T hT hk
      have hgq : g q = .SetV B xs := by
        rw [i1 q (by simp [h1]), hgk q h1, hv]
      refine ⟨g, fun y hy => (i1 y (by simp [hy])).trans (hgk y hy), fun y hy => ?_,
        fun p hp hk => ?_, ?_⟩
      · obtain ⟨a1, a2⟩ := hy _ (.head _)
        rw [i0 y fun t ht => hy t (.tail _ ht)]
        simp [g1, a1, a2]
      · obtain ⟨t, ht, hk⟩ := hk
        rcases List.mem_cons.mp ht with rfl | ht
        · rcases hk with hk | hk
          · rw [hk, i1 e (by simp), hge]; exact hpe p hp hk
          · rw [hk, i1 rest (by simp), hgr]; exact hpr p hp hk
        · exact i2 p hp ⟨t, ht, hk⟩
      · intro q' e' rest' hm
        rcases List.mem_cons.mp hm with he | hm
        · cases he
          refine ⟨A, B, xs, hE, congrArg _ hgq, hxs, fun hn => ?_⟩
          obtain ⟨x, xs', B', a1, a2, a3⟩ := hne hn
          exact ⟨x, xs', B', a1, congrArg _ ((i1 e (by simp)).trans (hge.trans a2)),
            congrArg _ ((i1 rest (by simp)).trans (hgr.trans a3))⟩
        · exact i3 _ _ _ hm
    · cases h5

end Inox.Joined
