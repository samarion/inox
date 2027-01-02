/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.TidyInv
public import Inox.Encoded
public import Inox.MonoWith
public import Inox.SortTyping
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

/-- Each check of `cks` at the constructor `c` is of a field of `c` of type `wbag`. -/
def ChecksBags (N : Names) (P : Program) (c : Id) (cks : List (Id × Id × Ty)) : Prop :=
  ∀ f Y, (c, f, Y) ∈ cks → ∃ (c' s : Id) (ps : List Param) (j : Nat) (A : Ty),
    lookup_ctor (Inox.Joined.pCs P) c = .Ok (.Constructor c' s ps) ∧
      (param_ids ps).Nodup ∧ ps[j]? = some (.Param f (.ADTType N.wbag [A]))

/-- Every field of `c` at a position that `marks` marks has type `wbag` and has a check in `cks`, and `c`'s fields have
distinct names. -/
def MarksCovered (N : Names) (P : Program) (marks : List Bool) (c : Id) (cks : List (Id × Id × Ty)) : Prop :=
  ∀ c' s ps, lookup_ctor (Inox.Joined.pCs P) c = .Ok (.Constructor c' s ps) →
    (param_ids ps).Nodup ∧ ∀ (j : Nat), marks[j]? = some true →
      ∃ f A Y, ps[j]? = some (.Param f (.ADTType N.wbag [A])) ∧ (c, f, Y) ∈ cks

/-- Whether each check of `cks` at `c` is of a field of `c` of type `wbag` (`ChecksBags`). -/
def checksBagsCheck (N : Names) (cs : List Constructor) (c : Id) (cks : List (Id × Id × Ty)) : Bool :=
  cks.all fun (c0, f, _) => c0 != c || match lookup_ctor cs c with
    | .Ok (.Constructor _ _ ps) => decide (param_ids ps).Nodup && match fieldIdx f ps with
      | some j => match ps[j]? with
        | some (.Param _ (.ADTType s [_])) => s == N.wbag
        | _ => false
      | none => false
    | _ => false

theorem checksBagsCheck_sound {N : Names} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes} {c : Id}
    {cks : List (Id × Id × Ty)} (h : checksBagsCheck N cs c cks = true) :
    ChecksBags N (.Program fs cs ss is q ft) c cks := by
  intro f Y hm
  have h := List.all_eq_true.1 h _ hm
  simp only [bne_self_eq_false, Bool.false_or] at h
  split at h
  · next c' s ps hl =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · next j hj =>
      obtain ⟨T, hT⟩ := fieldIdx_sound hj
      rw [hT] at h
      split at h
      · next s' A he =>
        cases he
        simp only [beq_iff_eq] at h
        exact ⟨c', s, ps, j, A, hl, h.1, h.2 ▸ hT⟩
      · cases h
    · cases h
  · cases h

/-- Whether every field of `c` at a position that `marks` marks has type `wbag` and a check in `cks`
(`MarksCovered`). -/
def marksCoveredCheck (N : Names) (cs : List Constructor) (marks : List Bool) (c : Id)
    (cks : List (Id × Id × Ty)) : Bool :=
  match lookup_ctor cs c with
  | .Ok (.Constructor _ _ ps) =>
    decide (param_ids ps).Nodup &&
      (List.range marks.length).all fun j => marks[j]? != some true ||
        match ps[j]? with
        | some (.Param f (.ADTType s [_])) => s == N.wbag && cks.any fun (c0, f0, _) => c0 == c && f0 == f
        | _ => false
  | _ => false

theorem marksCoveredCheck_sound {N : Names} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes} {marks : List Bool} {c : Id}
    {cks : List (Id × Id × Ty)} (h : marksCoveredCheck N cs marks c cks = true) :
    MarksCovered N (.Program fs cs ss is q ft) marks c cks := by
  intro c' s ps hl
  unfold marksCoveredCheck at h
  rw [hl] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have hlt : j < marks.length := by
    by_contra hn
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)] at hj
    cases hj
  have h := h.2 j hlt
  simp only [hj, bne_self_eq_false, Bool.false_or] at h
  split at h
  · next f s' A hps =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at h
    obtain ⟨rfl, ⟨⟨c0, f0, Y⟩, hm, rfl, rfl⟩⟩ := h
    exact ⟨f, A, Y, hps, hm⟩
  · cases h

/-- `tidyInvCheck`, which also checks that every checked field has type `wbag` and every marked position is checked. -/
def tidyInvFullCheck (N : Names) (fs : List FunDef) (cs : List Constructor) (pos g : Id) (ctorsOf : List Id)
    (marks : Id → List Bool) : Bool :=
  match lookup_fun fs g with
  | .Ok (.FunDef _ _ [x] _ _ body) => match readChecks N pos x body with
    | some cks => ctorsOf.all fun c =>
      checksMarkedCheck cs (marks c) c cks && checksBagsCheck N cs c cks && marksCoveredCheck N cs (marks c) c cks
    | none => false
  | _ => false

theorem tidyInvFullCheck_sound {N : Names} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is : List Interpretation} {q : FunctionEquality} {ft : FunctionTypes} {pos g : Id} {ctorsOf : List Id}
    {marks : Id → List Bool} (h : tidyInvFullCheck N fs cs pos g ctorsOf marks = true) :
    ∃ cks, TidyInvFn N pos g cks (.Program fs cs ss is q ft) ∧
      ∀ c ∈ ctorsOf, ChecksMarked (.Program fs cs ss is q ft) (marks c) c cks ∧
        ChecksBags N (.Program fs cs ss is q ft) c cks ∧
        MarksCovered N (.Program fs cs ss is q ft) (marks c) c cks := by
  unfold tidyInvFullCheck at h
  split at h
  · next g' tps x pts r body hl =>
    split at h
    · next cks hr =>
      refine ⟨cks, ⟨g', tps, x, pts, r, by rw [hl, readChecks_sound hr]⟩, fun c hc => ?_⟩
      have h := List.all_eq_true.1 h c hc
      simp only [Bool.and_eq_true] at h
      exact ⟨checksMarkedCheck_sound h.1.1, checksBagsCheck_sound h.1.2, marksCoveredCheck_sound h.2⟩
    · cases h
  · cases h

/-! ## `EncInvAt` for sorts whose invariant is `invChecks` of `pos` -/

theorem ev_if_with {O : Oracle} {qa : Question → Bool} {P : Program} {fuel : Int}
    {env : Env} {c t e : Expr} {b : Bool} (hc : eval_bool_with O qa P true fuel env c = .Ok b) :
    eval_with O qa P true fuel env (.IfExpr c t e) = eval_with O qa P true fuel env (if b then t else e) := by
  rw [eval_with, hc]
  cases b <;> simp

/-- **`pos` decides `SumTree` on typed trees**, uniformly in the oracle's answers `qa` and with fuel above a bound. -/
theorem pos_eval_bool {O : Oracle} {P : Program} {N : Names} {pos : Id}
    (hO : O.Sound) (hN : N.Distinct) (hB : HasBags N P) (hP : HasPos N pos P)
    {K : Value → Prop} {t : Value} (ht : Tree N K t) :
    ∃ (b : Bool) (d : Nat), (b = true ↔ SumTree N t) ∧
      ∀ (qa : Question → Bool) (fuel : Int) (tps' : List Ty) (tenv : List TypeBinding),
        (d : Int) < fuel → call_with O qa P true fuel pos tps' tenv [t] = .Ok (.BoolV b) := by
  induction ht with
  | leaf tps =>
    refine ⟨true, 0, ⟨fun _ => .leaf tps, fun _ => rfl⟩, fun qa fuel tps' tenv hf => ?_⟩
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨_, _, hpos⟩ := hP
    rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hpos, bind_all, posBody]
    simp [eval_with, eval_bool_with, lookup_var, env_vars, hN.node_leaf, hN.elem_leaf]
  | elem tps k n _ _ =>
    refine ⟨decide (0 < n), 0, ⟨fun h => .elem tps k n (of_decide_eq_true h),
      fun h => by cases h with | elem _ _ _ hn => exact decide_eq_true hn⟩, fun qa fuel tps' tenv hf => ?_⟩
    cases P with
    | Program fs cs ss is eq _ =>
    obtain ⟨-, -, helem⟩ := hB
    obtain ⟨_, _, hpos⟩ := hP
    rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
    simp only [hpos, bind_all, posBody]
    simp [eval_with, eval_bool_with, lookup_var, env_vars, hN.node_elem, helem, select_field, hN.key_value, arith_lt]
  | node tps op a b _ _ iha ihb =>
    by_cases h0 : op = 0
    · subst h0
      obtain ⟨b1, d1, h1, e1⟩ := iha
      obtain ⟨b2, d2, h2, e2⟩ := ihb
      refine ⟨b1 && b2, max d1 d2 + 1, ?_, fun qa fuel tps' tenv hf => ?_⟩
      · constructor
        · intro h
          rw [Bool.and_eq_true] at h
          exact .node tps (h1.1 h.1) (h2.1 h.2)
        · intro h
          cases h with
          | node _ ha hb => rw [Bool.and_eq_true]; exact ⟨h1.2 ha, h2.2 hb⟩
      · have ea := fun tenv' => e1 qa (fuel - 1) [Ty.TypeParameter N.T] tenv' (by omega)
        have eb := fun tenv' => e2 qa (fuel - 1) [Ty.TypeParameter N.T] tenv' (by omega)
        cases P with
        | Program fs cs ss is eq _ =>
        obtain ⟨-, hnode, -⟩ := hB
        obtain ⟨_, _, hpos⟩ := hP
        rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
        simp only [hpos, bind_all, posBody]
        simp only [eval_with, eval_bool_with, eval_list_with, lookup_var, env_vars, env_types, hnode, select_field,
          hN.op_left, hN.op_right, hN.left_right, hO.value_eq, decide_true, dite_true, dite_false]
        cases b1 <;> simp [ea, eb]
    · refine ⟨false, 0, ⟨fun h => by cases h, fun h => by cases h; exact h0 rfl⟩, fun qa fuel tps' tenv hf => ?_⟩
      cases P with
      | Program fs cs ss is eq _ =>
      obtain ⟨-, hnode, -⟩ := hB
      obtain ⟨_, _, hpos⟩ := hP
      rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [hpos, bind_all, posBody]
      simp [eval_with, eval_bool_with, eval_list_with, lookup_var, env_vars, hnode, select_field, hN.op_left,
        hN.op_right, hN.left_right, hO.value_eq, h0]

/-- Field `f` of the value of constructor `c` with fields `vs` wraps the tree `u`. -/
def FieldTreeOf (P : Program) (N : Names) (c : Id) (vs : List Value) (f : Id) (u : Value) : Prop :=
  ∃ c' s ps tw, lookup_ctor (Inox.Joined.pCs P) c = .Ok (.Constructor c' s ps) ∧
    select_field ps vs f = .Ok (.ADTV N.wrap tw [u])

theorem FieldTreeOf.eq {P : Program} {N : Names} {c : Id} {vs : List Value} {f : Id} {u1 u2 : Value}
    (h1 : FieldTreeOf P N c vs f u1) (h2 : FieldTreeOf P N c vs f u2) : u1 = u2 := by
  obtain ⟨_, _, _, _, hl1, hs1⟩ := h1
  obtain ⟨_, _, _, _, hl2, hs2⟩ := h2
  rw [hl1] at hl2
  cases hl2
  rw [hs1] at hs2
  cases hs2
  rfl

/-- **`invChecks` followed by `true` decides whether the checked fields wrap sums**, uniformly in `qa` and with fuel
above a bound. -/
theorem invChecks_eval_bool {O : Oracle} {P : Program} {N : Names} {pos eq : Id}
    (hO : O.Sound) (hN : N.Distinct) (hB : HasBags N P) (hP : HasPos N pos P) (hW : HasWrap N eq P)
    {env : Env} {x c : Id} {tps : List Ty} {vs : List Value}
    (hx : lookup_var (env_vars env) x = .Ok (.ADTV c tps vs)) :
    ∀ {cks : List (Id × Id × Ty)},
      (∀ f Y, (c, f, Y) ∈ cks → ∃ u, FieldTreeOf P N c vs f u ∧ ∃ K, Tree N K u) →
      ∃ (b : Bool) (m : Int),
        (b = true ↔ ∀ f Y, (c, f, Y) ∈ cks → ∃ u, FieldTreeOf P N c vs f u ∧ SumTree N u) ∧
        ∀ (qa : Question → Bool) (fuel : Int), m < fuel →
          eval_with O qa P true fuel env (invChecks N pos x (.BooleanLiteral true) cks) = .Ok (.BoolV b)
  | [], _ => ⟨true, 0, ⟨fun _ _ _ h => nomatch h, fun _ => rfl⟩, fun _ _ _ => by simp [invChecks, eval_with]⟩
  | (c0, f0, Y0) :: rest, hf => by
    obtain ⟨b2, m2, hiff2, hev2⟩ :=
      invChecks_eval_bool hO hN hB hP hW hx (cks := rest) fun f Y hm => hf f Y (List.mem_cons_of_mem _ hm)
    by_cases hc : c0 = c
    · subst hc
      obtain ⟨u, hft, _, htr⟩ := hf f0 Y0 List.mem_cons_self
      obtain ⟨b1, d1, hiff1, hev1⟩ := pos_eval_bool hO hN hB hP htr
      refine ⟨b1 && b2, max (d1 : Int) m2, ?_, fun qa fuel hfl => ?_⟩
      · constructor
        · intro h f Y hm
          rw [Bool.and_eq_true] at h
          rcases List.mem_cons.1 hm with e | hm
          · simp only [Prod.mk.injEq] at e
            obtain ⟨rfl, rfl⟩ := e.2
            exact ⟨u, hft, hiff1.1 h.1⟩
          · exact hiff2.1 h.2 f Y hm
        · intro h
          rw [Bool.and_eq_true]
          refine ⟨?_, hiff2.2 fun f Y hm => h f Y (List.mem_cons_of_mem _ hm)⟩
          obtain ⟨u', hft', hsum⟩ := h f0 Y0 List.mem_cons_self
          cases hft.eq hft'
          exact hiff1.2 hsum
      · obtain ⟨c', s', ps, tw, hl, hsel⟩ := hft
        cases P with
        | Program fs' cs ss is q ft =>
        obtain ⟨hwc, -⟩ := hW
        simp only [Inox.Joined.pCs] at hl
        simp only [invChecks]
        rw [ev_if_with (b := true) (by simp [eval_bool_with, eval_with, hx])]
        simp only [ite_true]
        have heu : eval_with O qa (.Program fs' cs ss is q ft) true fuel env
            (.ADTSelector (.ADTSelector (.Variable x) f0) N.tree) = .Ok u := by
          simp [eval_with, hx, hl, hsel, hwc, select_field]
        rw [ev_if_with (b := b1) (by
          simp [eval_bool_with, eval_with, eval_list_with, heu, hev1 qa fuel _ (env_types env) (by omega)])]
        cases b1
        · simp [eval_with]
        · simpa using hev2 qa fuel (by omega)
    · refine ⟨b2, m2, ?_, fun qa fuel hfl => ?_⟩
      · constructor
        · intro h f Y hm
          rcases List.mem_cons.1 hm with e | hm
          · simp only [Prod.mk.injEq] at e; exact absurd e.1.symm hc
          · exact hiff2.1 h f Y hm
        · intro h; exact hiff2.2 fun f Y hm => h f Y (List.mem_cons_of_mem _ hm)
      · simp only [invChecks]
        rw [ev_if_with (b := false) (by simp [eval_bool_with, eval_with, hx, hc])]
        simpa using hev2 qa fuel hfl

theorem forall2_getElem? {α β : Type} {p : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ p xs ys → ∀ {j : Nat} {y : β}, ys[j]? = some y →
      ∃ x, xs[j]? = some x ∧ p x y
  | [], [], .nil, _, _, h => by simp at h
  | x :: _, y :: _, .cons hx hxs, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨x, rfl, hx⟩
  | _ :: _, _ :: _, .cons _ hxs, j + 1, _, h => forall2_getElem? hxs (by simpa using h)

/-- **`EncInvAt` for a sort whose invariant is `invChecks` of `pos`**, where the checks mark every field of type `wbag`
and cover every mark in `encChecks`. -/
theorem encInvAt_of {O : Oracle} {P : Program} {N : Names} {S : Sig} {inv bi eq pos s g : Id}
    {tps : List Id} {args args' : List Ty} {k : Kind} {cks : List (Id × Id × Ty)}
    (hO : O.Sound) (hT : O.Answered) (hN : N.Distinct)
    (hB : HasBags N P) (hS : HasSort N inv bi P) (hW : HasWrap N eq P)
    (hOt : OnlyTrees N P) (hOw : OnlyWrap N P) (hP : HasPos N pos P)
    (hfn : TidyInvFn N pos g cks P)
    (hM : ∀ c ps, CtorDef P c s ps → ChecksMarked P (S.encChecks c) c cks)
    (hCb : ∀ c ps, CtorDef P c s ps → ChecksBags N P c cks)
    (hMc : ∀ c ps, CtorDef P c s ps → MarksCovered N P (S.encChecks c) c cks)
    (hkb : ∀ c ks, CtorKind S c s args k ks → ∀ j, (S.encChecks c)[j]? = some true → ∃ i, ks[j]? = some (.bag i)) :
    EncInvAt O P N S s tps args args' k g := by
  have det : ∀ c ps' vs', CtorDef P c s ps' → FieldsTyped O P tps args' vs' ps' →
      ∃ b : Bool, O.Det (.invariant_holds P g args' [] (.ADTV c (erase_all args') vs')) b ∧
        (b = true ↔ ∀ f Y, (c, f, Y) ∈ cks → ∃ u, FieldTreeOf P N c vs' f u ∧ SumTree N u) := by
    intro c ps' vs' hcd hf
    have hft : ∀ f Y, (c, f, Y) ∈ cks → ∃ u, FieldTreeOf P N c vs' f u ∧ ∃ K, Tree N K u := by
      intro f Y hm
      obtain ⟨c', s', ps, j, A, hl, hnd, hj⟩ := hCb c ps' hcd f Y hm
      have hl0 : ∃ c0, lookup_ctor (Inox.Joined.pCs P) c = .Ok (.Constructor c0 s ps') := by
        cases P; exact hcd
      obtain ⟨c0, hl0⟩ := hl0
      rw [hl] at hl0
      cases hl0
      obtain ⟨w, hwj, hwT⟩ := forall2_getElem? hf hj
      have hw : O.has_type P (.Env (bind_types tps args' []) []) w (.ADTType N.wbag [A]) = true :=
        hO.det (hwT [])
      obtain ⟨tc, targs, rfl, -, htr, -⟩ := wrap_of_typed hO hT hN hB hS hOt hW hOw hw
      exact ⟨_, ⟨c0, s, ps', _, hl, select_field_at hnd hj hwj⟩, _, htr⟩
    obtain ⟨g', tps0, x, pts, r, hfd⟩ := hfn
    have hinv := invChecks_eval_bool hO hN hB hP hW
      (env := .Env (bind_types tps0 args' []) [⟨x, .ADTV c (erase_all args') vs'⟩])
      (x := x) (c := c) (tps := erase_all args') (vs := vs')
      (by simp [lookup_var, env_vars]) hft
    obtain ⟨b, m, hiff, hev⟩ := hinv
    refine ⟨b, Oracle.Det.step fun qa _ => ?_, hiff⟩
    have hc : ∀ fuel, max m 0 + 2 ≤ fuel →
        call_with O qa P true fuel g args' [] [.ADTV c (erase_all args') vs'] = .Ok (.BoolV b) := by
      intro fuel hfl
      cases P with
      | Program fs' cs ss is q ft =>
      rw [call_with, dite_eq_right_of_eq_false (eq_false (by omega))]
      simp only [hfd, bind_all]
      exact hev qa (fuel - 1) (by omega)
    simp only [Oracle.rhsWith]
    cases b
    · refine Bool.eq_false_iff.2 fun h => ?_
      obtain ⟨fuel, r, hr, hv⟩ := of_decide_eq_true h
      have h1 := Inox.BridgeWith.call_mono_all (qa := qa) (g := true) hO (Int.le_max_left fuel (max m 0 + 2))
        g args' [] [.ADTV c (erase_all args') vs']
      have h2 := Inox.BridgeWith.call_mono_all (qa := qa) (g := true) hO (Int.le_max_right fuel (max m 0 + 2))
        g args' [] [.ADTV c (erase_all args') vs']
      have e := (h1.ok hr).symm.trans (h2.ok (hc _ (le_refl _)))
      cases e
      simp [value_holds_with] at hv
    · exact decide_eq_true ⟨max m 0 + 2, .BoolV true, by simp [hc _ (le_refl _), value_holds_with]⟩
  refine ⟨fun n g' hg c ps' vs' hcd hf _ => by cases hg; obtain ⟨b, hd, -⟩ := det c ps' vs' hcd hf; exact ⟨b, hd⟩,
    fun c ks ps' vs' hk hcd hf hd => ?_, fun c ks ps' vs' hk hcd hf ht => ?_⟩
  · obtain ⟨b, hdet, hiff⟩ := det c ps' vs' hcd hf
    have hb : b = true := hiff.2 fun f Y hm => by
      obtain ⟨c', s', ps, j, T, hl, hnd, hj, hck⟩ := hM c ps' hcd f Y hm
      obtain ⟨i, hi⟩ := hkb c ks hk j hck
      obtain ⟨v, hvj, tw, u, rfl, hsum⟩ := hd j i hck hi
      exact ⟨u, ⟨c', s', ps, tw, hl, select_field_at hnd hj hvj⟩, hsum⟩
    exact hb ▸ hdet
  · obtain ⟨b, hdet, hiff⟩ := det c ps' vs' hcd hf
    have hb : b = true := (hO.det hdet).symm.trans ht
    have hall := hiff.1 hb
    intro j i hck hi
    have hl0 : ∃ c0, lookup_ctor (Inox.Joined.pCs P) c = .Ok (.Constructor c0 s ps') := by
      cases P; exact hcd
    obtain ⟨c0, hl0⟩ := hl0
    obtain ⟨hnd, hcov⟩ := hMc c ps' hcd c0 s ps' hl0
    obtain ⟨f, A, Y, hj, hm⟩ := hcov j hck
    obtain ⟨u, hft, hsum⟩ := hall f Y hm
    obtain ⟨w, hwj, hwT⟩ := forall2_getElem? hf hj
    have hw : O.has_type P (.Env (bind_types tps args' []) []) w (.ADTType N.wbag [A]) = true :=
      hO.det (hwT [])
    obtain ⟨_, _, rfl, -, -, -⟩ := wrap_of_typed hO hT hN hB hS hOt hW hOw hw
    have hft' : FieldTreeOf P N c vs' f _ := ⟨c0, s, ps', _, hl0, select_field_at hnd hj hwj⟩
    cases hft.eq hft'
    exact ⟨_, hwj, _, _, rfl, hsum⟩

end Inox.Encoded
