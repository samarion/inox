/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TidyInv
public import Inox.Encoded
import all Inox.Semantics
import all Inox.FEval

@[expose] public section

/-!
# The invariants that sorts have only in the encoded program

Where the encoder keeps the fields of bags of a sort free of keys of multiplicity 0, the encoded sort has an invariant
that the input's hasn't: for each of these fields, `pos` gives `true` on its tree (`Inox.Bags.invChecks`, with `true`
after the checks). Where the encoder builds a value of the sort, it gives these fields to the function that drops the
keys of multiplicity 0 (`Inox.Encoded.Encodes.adtDrop`), whose results are sums (`Inox.Encoded.Dropped`), on which `pos`
gives `true` with enough fuel (`Inox.Bags.pos_of_sumTree`). So the invariant holds of them from some fuel on
(`Inox.Encoded.EncInvs`, `encInvs_of`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.Bags

/-- The program has the function `g`, of one parameter, whose body is the checks `cks` of `pos` followed by `true`: the
invariant of a sort that only the encoded program has. -/
def TidyInvFn (N : Names) (pos g : Id) (cks : List (Id × Id × Ty)) : Program → Prop
  | .Program fs _ _ _ _ _ => ∃ g' tps x pts r,
      lookup_fun fs g = .Ok (.FunDef g' tps [x] pts r (invChecks N pos x (.BooleanLiteral true) cks))

/-- Each check of `cks` at the constructor `c` is of a field of `c`, whose position `cs` marks: the constructor has
fields of distinct names, of which the field of the check is the `j`-th, and `cs[j]` is `true`. -/
def ChecksMarked (P : Program) (cs : List Bool) (c : Id) (cks : List (Id × Id × Ty)) : Prop :=
  ∀ f Y, (c, f, Y) ∈ cks → ∃ (c' s : Id) (ps : List Param) (j : Nat) (T : Ty), lookup_ctor (Inox.Joined.pCs P) c = .Ok (.Constructor c' s ps) ∧
    (param_ids ps).Nodup ∧ ps[j]? = some (Param.Param f T) ∧ cs[j]? = some true

/-- A bound above the bounds of the elements of a list, for a property that holds above its bound. -/
theorem bound_of_forall {α : Type} {p : α → Int → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ d : Int, ∀ n, d < n → p a n) → ∃ D : Int, ∀ a ∈ l, ∀ n, D < n → p a n
  | [], _ => ⟨0, fun _ h => nomatch h⟩
  | a :: l, h => by
    obtain ⟨d, hd⟩ := h a List.mem_cons_self
    obtain ⟨D, hD⟩ := bound_of_forall (l := l) fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨max d D, fun b hb n hn => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hd n (by omega)
    · exact hD b hb n (by omega)

section
variable {O : Oracle} {P : Program} {N : Names} {pos : Id}

/-- **`pos` gives `true` on sums** with more fuel than their depth, under any assumptions (`Inox.Bags.pos_of_sumTree`
fixes them before the depth). -/
theorem pos_of_sumTree_all (hO : O.Sound) (hN : N.Distinct) (hB : HasBags N P) (hP : HasPos N pos P)
    {t : Value} (ht : SumTree N t) : ∃ d : Nat, ∀ (A : Asm) (fuel : Int) (tps : List Ty) (tenv : List TypeBinding),
      (d : Int) < fuel → fcallA A noGraph O P fuel pos tps tenv [t] = .Ok (.BoolV true) := by
  induction ht with
  | leaf tps =>
    refine ⟨0, fun A fuel tps' tenv hf => ?_⟩
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hB
    obtain ⟨_, _, hpos⟩ := hP
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hpos, bind_all, posBody]
    simp [fevalA, feval_boolA, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf]
  | elem tps k n hn =>
    refine ⟨0, fun A fuel tps' tenv hf => ?_⟩
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hB
    obtain ⟨_, _, hpos⟩ := hP
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hpos, bind_all, posBody]
    simp [fevalA, feval_boolA, lookup_var, env_vars, hN.node_elem, helem, select_field, hN.key_value, arith_lt, hn]
  | node tps _ _ iha ihb =>
    obtain ⟨d1, h1⟩ := iha
    obtain ⟨d2, h2⟩ := ihb
    refine ⟨max d1 d2 + 1, fun A fuel tps' tenv hf => ?_⟩
    have e1 := fun tenv' => h1 A (fuel - 1) [Ty.TypeParameter N.T] tenv' (by omega)
    have e2 := fun tenv' => h2 A (fuel - 1) [Ty.TypeParameter N.T] tenv' (by omega)
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨⟨_, _, hget⟩, hnode, helem⟩ := hB
    obtain ⟨_, _, hpos⟩ := hP
    rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hpos, bind_all, posBody]
    simp [fevalA, feval_boolA, feval_listA, lookup_var, env_vars, env_types, hnode, select_field, hN.op_left,
      hN.op_right, hN.left_right, hO.value_eq, e1, e2]

end

section
variable {O : Oracle} {N : Names} {S : Sig}

/-- **The invariants that sorts have only in the encoded program hold of the values whose checked fields are dropped**:
where each of these invariants is the checks of `pos` of the fields that `encChecks` marks (`TidyInvFn`,
`ChecksMarked`), in a program with the encoder's bags, its wrapper and `pos`. -/
theorem encInvs_of {P : Program} (hO : O.Sound) (hN : N.Distinct) (hB : HasBags N P) {eq : Id} (hW : HasWrap N eq P)
    {pos : Id} (hP : HasPos N pos P)
    (h : ∀ s g, S.encInvs s = some g → S.invs s ≠ some g → S.invs s = none ∧ ∃ cks, TidyInvFn N pos g cks P ∧
      ∀ c fs, (S.ctors c = some (s, fs) ∨ S.pctors c = some (s, fs)) → ChecksMarked P (S.encChecks c) c cks) :
    EncInvs O P N S := by
  intro s g h1 h2
  obtain ⟨hn, cks, hg, hc⟩ := h s g h1 h2
  refine ⟨hn, fun c fs hcs tps vs hv => ?_⟩
  have hm := hc c fs hcs
  -- each check of `c` is of a field that wraps a sum, on whose tree `pos` gives `true` above a bound
  have hbd : ∀ a ∈ cks, ∃ d : Int, ∀ n, d < n → a.1 = c → ∃ (c' s' : Id) (ps : List Param) (j : Nat) (T : Ty) (tw : List Ty) (t : Value),
      lookup_ctor (Inox.Joined.pCs P) c = .Ok (.Constructor c' s' ps) ∧ (param_ids ps).Nodup ∧
      ps[j]? = some (Param.Param a.2.1 T) ∧ vs[j]? = some (Value.ADTV N.wrap tw [t]) ∧
      ∀ (A : Asm) tps' tenv, fcallA A noGraph O P n pos tps' tenv [t] = .Ok (.BoolV true) := by
    intro ⟨c0, f, Y⟩ ha
    by_cases e : c0 = c
    · subst e
      obtain ⟨c', s', ps, j, T, hl, hnd, hj, hck⟩ := hm f Y ha
      obtain ⟨v, hvj, tw, t, rfl, ht⟩ := hv j hck
      obtain ⟨d, hd⟩ := pos_of_sumTree_all hO hN hB hP ht
      exact ⟨d, fun n hn _ => ⟨c', s', ps, j, T, tw, t, hl, hnd, hj, hvj, fun A tps' tenv => hd A n tps' tenv hn⟩⟩
    · exact ⟨0, fun _ _ h => absurd h e⟩
  obtain ⟨D, hD⟩ := bound_of_forall hbd
  refine ⟨max D 0 + 2, fun f hf A tys => ?_⟩
  have hD0 : D ≤ max D 0 ∧ 0 ≤ max D 0 := ⟨le_max_left _ _, le_max_right _ _⟩
  cases P with
  | Program fs' cs ss is q ft =>
  obtain ⟨hwc, -⟩ := hW
  obtain ⟨g', tps0, x, pts, r, hfd⟩ := hg
  rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega))]
  simp only [hfd, bind_all]
  refine invChecks_of (c := c) (tps := erase_all (O.resolve_all tys tps)) (vs := vs)
    (by simp [lookup_var, env_vars]) (by simp [fevalA]) ?_
  intro f' Y hmem
  obtain ⟨c', s', ps, j, T, tw, t, hl, hnd, hj, hvj, hpos⟩ := hD _ hmem (f - 1) (by omega) rfl
  refine ⟨t, ?_, hpos _ _ _⟩
  have hsel := select_field_at hnd hj hvj
  simp only [Inox.Joined.pCs] at hl
  simp [fevalA, lookup_var, env_vars, hl, hsel, hwc, select_field, noGraph]

end

/-! ## Checks that decide these conditions -/

/-- The checks of `pos` of the invariant whose body is `b`, of its parameter `x`, where `b` is `invChecks` of them
followed by `true`. -/
def readChecks (N : Names) (pos x : Id) : Expr → Option (List (Id × Id × Ty))
  | .BooleanLiteral true => some []
  | .IfExpr (.IsConstructor (.Variable x1) c)
      (.IfExpr (.FunctionInvocation p [Y] [.ADTSelector (.ADTSelector (.Variable x2) f) tr]) r1 (.BooleanLiteral false))
      r2 =>
    if x1 == x && x2 == x && p == pos && tr == N.tree && Inox.Input.exprEq r1 r2 then
      (readChecks N pos x r1).map ((c, f, Y) :: ·)
    else none
  | _ => none

theorem readChecks_sound {N : Names} {pos x : Id} {b : Expr} {cks : List (Id × Id × Ty)}
    (h : readChecks N pos x b = some cks) : b = invChecks N pos x (.BooleanLiteral true) cks := by
  fun_induction readChecks N pos x b generalizing cks with
  | case1 => simp only [Option.some.injEq] at h; subst h; rfl
  | case2 c p Y f tr r1 r2 x1 x2 hc ih =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, he⟩ := hc
    cases Inox.Input.exprEq_eq he
    obtain ⟨cks', h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [ih h1]; rfl
  | case3 => cases h
  | case4 => cases h

/-- The position of the field `f` among the fields `ps`. -/
def fieldIdx (f : Id) : List Param → Option Nat
  | [] => none
  | .Param g _ :: ps => if g == f then some 0 else (fieldIdx f ps).map (· + 1)

theorem fieldIdx_sound {f : Id} : ∀ {ps : List Param} {j : Nat}, fieldIdx f ps = some j → ∃ T, ps[j]? = some (Param.Param f T)
  | [], _, h => by simp [fieldIdx] at h
  | .Param g T :: ps, j, h => by
    simp only [fieldIdx] at h
    split at h
    · next hg => simp only [beq_iff_eq] at hg; subst hg; cases h; exact ⟨T, rfl⟩
    · obtain ⟨j', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨T', hT⟩ := fieldIdx_sound h1
      exact ⟨T', by simpa using hT⟩

/-- Whether each check of `cks` at the constructor `c` is of a field that `marks` marks (`ChecksMarked`). -/
def checksMarkedCheck (cs : List Constructor) (marks : List Bool) (c : Id) (cks : List (Id × Id × Ty)) : Bool :=
  cks.all fun (c0, f, _) => c0 != c || match lookup_ctor cs c with
    | .Ok (.Constructor _ _ ps) => decide (param_ids ps).Nodup && match fieldIdx f ps with
      | some j => marks[j]? == some true
      | none => false
    | _ => false

theorem checksMarkedCheck_sound {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes} {marks : List Bool} {c : Id}
    {cks : List (Id × Id × Ty)} (h : checksMarkedCheck cs marks c cks = true) :
    ChecksMarked (.Program fs cs ss is q ft) marks c cks := by
  unfold ChecksMarked
  intro f Y hm
  have h := List.all_eq_true.1 h _ hm
  simp only [bne_self_eq_false, Bool.false_or] at h
  split at h
  · next c' s ps hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · next j hj =>
      obtain ⟨T, hT⟩ := fieldIdx_sound hj
      exact ⟨c', s, ps, j, T, hl, h.1, hT, by simpa using h.2⟩
    · simp at h
  · cases h

/-- Whether the functions `fs` have `pos`, whose body is `posBody` (`HasPos`). -/
def posCheck (N : Names) (fs : List FunDef) (pos : Id) : Bool :=
  match lookup_fun fs pos with
  | .Ok (.FunDef p [T] [b] _ _ body) => p == pos && T == N.T && b == N.b && Inox.Input.exprEq body (posBody N pos)
  | _ => false

theorem posCheck_sound {N : Names} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes} {pos : Id} (h : posCheck N fs pos = true) :
    HasPos N pos (.Program fs cs ss is q ft) := by
  unfold posCheck at h
  split at h
  · next p T b pts r body hl =>
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, he⟩ := h
    cases Inox.Input.exprEq_eq he
    exact ⟨pts, r, hl⟩
  · cases h

/-- Whether the function `g` of `fs` is an invariant of the checks of `pos` of its parameter followed by `true`, each
at a constructor of the sort `s` of a field that `marks` marks (`TidyInvFn`, `ChecksMarked`). -/
def tidyInvCheck (N : Names) (fs : List FunDef) (cs : List Constructor) (pos g : Id) (ctorsOf : List Id)
    (marks : Id → List Bool) : Bool :=
  match lookup_fun fs g with
  | .Ok (.FunDef _ _ [x] _ _ body) => match readChecks N pos x body with
    | some cks => ctorsOf.all fun c => checksMarkedCheck cs (marks c) c cks
    | none => false
  | _ => false

theorem tidyInvCheck_sound {N : Names} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes} {pos g : Id} {ctorsOf : List Id}
    {marks : Id → List Bool} (h : tidyInvCheck N fs cs pos g ctorsOf marks = true) :
    ∃ cks, TidyInvFn N pos g cks (.Program fs cs ss is q ft) ∧
      ∀ c ∈ ctorsOf, ChecksMarked (.Program fs cs ss is q ft) (marks c) c cks := by
  unfold tidyInvCheck at h
  split at h
  · next g' tps x pts r body hl =>
    split at h
    · next cks hr =>
      refine ⟨cks, ⟨g', tps, x, pts, r, by rw [hl, readChecks_sound hr]⟩, fun c hc => ?_⟩
      exact checksMarkedCheck_sound (List.all_eq_true.1 h c hc)
    · cases h
  · cases h

end Inox.Encoded
