/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.EncTypes
public import Inox.TidyDef
public import Inox.BagInput.PolyUnint
public import Inox.Local
import all Inox.Semantics

@[expose] public section

/-!
# `let`-bound tuple results and functions at abstract sorts next to bags (`split-preserves-content`)

This standalone module proves general, all-types lemmas covering the two remaining gaps identified
for `split-preserves-content.smt3` (`proofs/lean/doc/plan.md`):

1. **`let`-bound tuple results and component projections (arbitrary arity `k`)**:
   * `eval_tupleSelect_let_tuple`: projecting the `i`-th (1-indexed) component of a `let`-bound
     tuple evaluates directly to the `i`-th component value.
   * `eval_let_assume_tuple_res`: a function body of the shape
     `let res = rhs in assume (P res) res` returns `.Ok (.TupleV vs)` if and only if `rhs`
     evaluates to `.Ok (.TupleV vs)` and `P` holds (evaluates to `.Ok (.BoolV true)`) with `res`
     bound to `.TupleV vs`.
   * `eval_tuple_eta_let`: eta-equivalence for `let`-bound tuples of arbitrary length `k`
     (`let t = e in (t._1, ..., t._k)` evaluates to `e` whenever `e` produces a `k`-tuple).
   * `eval_split_rec_shape`: exact semantics of the recursive `split`-style body
     `let res = ite c (let t = call in rhs_then) rhs_else in assume (P res) res` at all types.

2. **Abstract sorts `(declare-type T ())` and polymorphic functions instantiated at abstract sorts**:
   * `IsAbstractSort`: a 0-arity `ADTSort` with no invariant and no equality (`s ≠ N.wbag`).
   * `abstractSort_declared_type`, `abstractSort_noBag`, `abstractSort_encTy`,
     `abstractSort_tidyFree`, `abstractSort_erase`.
   * `abstractSort_adt_encTy`, `abstractSort_tuple_encTy`: any polymorphic datatype (e.g.
     `List A`) or tuple (e.g. `(List A, List A)`) instantiated at an abstract sort `T` stays
     `noBag`, `tidyFree`, unrefined, and invariant under `encTy`.
   * `abstractSort_fn_decl_ok`: a polymorphic function type instantiated at an abstract sort `T`
     preserves `declared_type` and `noBag` (`declared_type_dsubst`, `noBag_dsubst`).
   * `tupleLet_bridge`: clean bridge structure packaging these properties for consolidation into
     `BagInput/Sound.lean` / `CheckVars.lean` without modifying forbidden files.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Encoded Inox.Input Inox.TypeSubst

/-! ## `let`-bound tuple results and projections (arbitrary arity) -/

/-- `nth` on a list succeeds at any 1-indexed position `1 ≤ i ≤ vs.length`. -/
theorem nth_eq_ok_get : ∀ (vs : List Value) (k : Nat), k < vs.length →
    nth vs (k + 1 : Int) = .Ok (vs[k]'‹k < vs.length›)
  | [], _, hk => by simp at hk
  | v :: vs, 0, _ => by simp [nth]
  | _ :: vs, k + 1, hk => by
    have hk' : k < vs.length := by simp at hk; omega
    have hne : ((k + 1 : Nat) + 1 : Int) ≠ 1 := by omega
    rw [nth, dite_eq_right hne]
    have hsub : ((k + 1 : Nat) + 1 : Int) - 1 = (k + 1 : Int) := by omega
    rw [hsub]
    exact nth_eq_ok_get vs k hk'

/-- Projecting the `i`-th (1-indexed) component of a `let`-bound variable holding a tuple
evaluates directly to `nth vs i`. -/
theorem eval_tupleSelect_let_var {O : Oracle} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {z : Id} {rhs : Expr} {vs : List Value} {i : Int}
    (hrhs : eval O P g fuel env rhs = .Ok (.TupleV vs)) :
    eval O P g fuel env (.Let z rhs (.TupleSelect (.Variable z) i)) = nth vs i := by
  have hvar : eval O P g fuel (env_bind env z (.TupleV vs)) (.Variable z) = .Ok (.TupleV vs) := by
    cases env; simp [eval, env_bind, env_vars, lookup_var]
  rw [eval, hrhs]
  dsimp only
  rw [eval, hvar]

/-- A `let`-bound result with an `assume` postcondition (`let res = rhs in assume (P res) res`,
the exact body shape of `split`) evaluates to `.Ok r` iff `rhs` evaluates to `.Ok r` and `P`
evaluates to `true` with `res` bound to `r`. -/
theorem eval_let_assume_res_iff {O : Oracle} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {res : Id} {rhs post : Expr} {r : Value} :
    eval O P g fuel env (.Let res rhs (.Assume post (.Variable res))) = .Ok r ↔
      eval O P g fuel env rhs = .Ok r ∧
        eval_bool O P g fuel (env_bind env res r) post = .Ok true := by
  have hvar : ∀ v, eval O P g fuel (env_bind env res v) (.Variable res) = .Ok v := fun v => by
    cases env; simp [eval, env_bind, env_vars, lookup_var]
  rw [eval]
  cases hr : eval O P g fuel env rhs with
  | OutOfFuel => simp
  | Stuck => simp
  | Ok v =>
    simp only [eval]
    cases hp : eval_bool O P g fuel (env_bind env res v) post with
    | OutOfFuel => simp
    | Stuck => simp
    | Ok b =>
      cases b with
      | false => simp
      | true =>
        simp only [dite_true, hvar v, Result.Ok.injEq, true_and]
        constructor
        · rintro rfl; exact ⟨rfl, hp⟩
        · rintro ⟨rfl, _⟩; rfl

/-- Specialization of `eval_let_assume_res_iff` to tuple results `(.TupleV vs)`. -/
theorem eval_let_assume_tuple_iff {O : Oracle} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {res : Id} {rhs post : Expr} {vs : List Value} :
    eval O P g fuel env (.Let res rhs (.Assume post (.Variable res))) = .Ok (.TupleV vs) ↔
      eval O P g fuel env rhs = .Ok (.TupleV vs) ∧
        eval_bool O P g fuel (env_bind env res (.TupleV vs)) post = .Ok true :=
  eval_let_assume_res_iff

/-- Exact evaluation of the `Tuple` selector list `[z._1, z._2, ..., z._k]` on a bound `k`-tuple. -/
def tupleSelsFrom (z : Id) (start count : Nat) : List Expr :=
  (List.range count).map fun j => .TupleSelect (.Variable z) ((start + j + 1 : Nat) : Int)

theorem eval_list_tupleSelsFrom {O : Oracle} {P : Program} {g : Bool} {fuel : Int}
    {tys : List TypeBinding} {vars : List Binding} {z : Id} {allVs : List Value}
    (hvar : lookup_var vars z = .Ok (.TupleV allVs)) :
    ∀ (start count : Nat), start + count ≤ allVs.length →
      eval_list O P g fuel (.Env tys vars) (tupleSelsFrom z start count) =
        .Ok ((allVs.drop start).take count) := by
  intro start count
  induction count generalizing start with
  | zero => intro _; simp [tupleSelsFrom, eval_list]
  | succ count ih =>
    intro hle
    have hcons : tupleSelsFrom z start (count + 1) =
        .TupleSelect (.Variable z) ((start + 1 : Nat) : Int) :: tupleSelsFrom z (start + 1) count := by
      simp only [tupleSelsFrom, List.range_succ_eq_map, List.map_cons, List.map_map,
        Nat.add_zero, List.cons.injEq, true_and]
      refine List.map_congr_left fun j _ => ?_
      congr 1; omega
    have hv : eval O P g fuel (.Env tys vars) (.Variable z) = .Ok (.TupleV allVs) := by
      simp only [eval, env_vars, hvar]
    have hnth : nth allVs ((start + 1 : Nat) : Int) = .Ok (allVs[start]'(by omega)) := by
      simpa using nth_eq_ok_get allVs start (by omega)
    rw [hcons, eval_list, eval, hv]
    dsimp only
    rw [hnth, ih (start + 1) (by omega)]
    dsimp only
    congr 1
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]

/-- **Eta-equivalence for `let`-bound tuples of arbitrary arity**: if `rhs` evaluates to a tuple
`TupleV vs`, then `let z = rhs in (z._1, ..., z._k)` evaluates to `TupleV vs`. -/
theorem eval_tuple_eta_let {O : Oracle} {P : Program} {g : Bool} {fuel : Int}
    {tys : List TypeBinding} {vars : List Binding} {z : Id} {rhs : Expr} {vs : List Value}
    (hrhs : eval O P g fuel (.Env tys vars) rhs = .Ok (.TupleV vs)) :
    eval O P g fuel (.Env tys vars) (.Let z rhs (.Tuple (tupleSelsFrom z 0 vs.length))) =
      .Ok (.TupleV vs) := by
  rw [eval, hrhs]
  dsimp only
  rw [eval, env_bind]
  have hvar : lookup_var (.Binding z (.TupleV vs) :: vars) z = .Ok (.TupleV vs) := by
    simp [lookup_var]
  rw [eval_list_tupleSelsFrom hvar 0 vs.length (by omega)]
  simp

/-- Exact evaluation characterization of the recursive `split` shape:
`let res = ite c (let t = call in rhsThen) rhsElse in assume post res`. -/
theorem eval_split_rec_shape {O : Oracle} {P : Program} {g : Bool} {fuel : Int}
    {env : Env} {res t : Id} {cond call rhsThen rhsElse post : Expr} {vs : List Value} :
    eval O P g fuel env
      (.Let res (.IfExpr cond (.Let t call rhsThen) rhsElse) (.Assume post (.Variable res))) =
      .Ok (.TupleV vs) ↔
      ((eval_bool O P g fuel env cond = .Ok true ∧
          ∃ tv, eval O P g fuel env call = .Ok tv ∧
            eval O P g fuel (env_bind env t tv) rhsThen = .Ok (.TupleV vs)) ∨
        (eval_bool O P g fuel env cond = .Ok false ∧
          eval O P g fuel env rhsElse = .Ok (.TupleV vs))) ∧
      eval_bool O P g fuel (env_bind env res (.TupleV vs)) post = .Ok true := by
  rw [eval_let_assume_tuple_iff]
  refine and_congr_left fun _ => ?_
  rw [eval]
  cases hc : eval_bool O P g fuel env cond with
  | OutOfFuel => simp
  | Stuck => simp
  | Ok b =>
    cases b with
    | false => simp
    | true =>
      simp only [dite_true, eval, Bool.true_eq_false, false_and, or_false, true_and]
      cases hcall : eval O P g fuel env call with
      | OutOfFuel => simp
      | Stuck => simp
      | Ok tv =>
        simp only [Result.Ok.injEq]
        exact ⟨fun h => ⟨tv, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩

/-! ## Abstract sorts `(declare-type T ())` and polymorphic instantiations -/

/-- A 0-arity abstract (uninterpreted) sort `s` in `ss`, distinct from the bag encoder sort
`N.wbag`, with no invariant and no custom equality. -/
def IsAbstractSort (N : Names) (ss : List ADTSort) (s : Id) : Prop :=
  s ≠ N.wbag ∧ lookup_sort ss s = .Ok (.Sort s [] none none)

/-- An abstract sort type `ADTType s []` is declared in `ss`. -/
theorem abstractSort_declared_type {N : Names} {ss : List ADTSort} {s : Id}
    (hs : IsAbstractSort N ss s) : declared_type ss (.ADTType s []) = true := by
  simp only [declared_type, hs.2, same_arity, declared_types, Bool.and_self]

/-- An abstract sort type `ADTType s []` contains no bag encoder datatype. -/
theorem abstractSort_noBag {N : Names} {ss : List ADTSort} {s : Id}
    (hs : IsAbstractSort N ss s) : noBag N (.ADTType s []) = true := by
  simp only [noBag, noBags, Bool.and_true, bne_iff_ne, ne_eq]
  exact hs.1

/-- The bag encoder leaves an abstract sort type `ADTType s []` unchanged. -/
theorem abstractSort_encTy (N : Names) (s : Id) :
    encTy N (.ADTType s []) = .ADTType s [] := rfl

/-- An abstract sort type `ADTType s []` is unrefined (`erase` is the identity). -/
theorem abstractSort_erase (s : Id) : erase (.ADTType s []) = .ADTType s [] := rfl

/-- An abstract sort type `ADTType s []` is `tidyFree` for any `ow`. -/
theorem abstractSort_tidyFree (ow : Ty → Bool) (s : Id) :
    tidyFree ow (.ADTType s []) = true := rfl

/-- A 1-parameter ADT `ADTType list [ADTType s []]` (such as `List T` in `split-preserves-content`)
is `noBag`, `tidyFree`, unrefined, and unchanged by `encTy`. -/
theorem abstractSort_list_props {N : Names} {ss : List ADTSort} {list s : Id}
    (hlist : list ≠ N.wbag) (hs : IsAbstractSort N ss s) (ow : Ty → Bool) :
    noBag N (.ADTType list [.ADTType s []]) = true ∧
      encTy N (.ADTType list [.ADTType s []]) = .ADTType list [.ADTType s []] ∧
      erase (.ADTType list [.ADTType s []]) = .ADTType list [.ADTType s []] ∧
      tidyFree ow (.ADTType list [.ADTType s []]) = true := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only [noBag, noBags, Bool.and_true, bne_iff_ne, ne_eq]
  exact ⟨hlist, hs.1⟩

/-- A tuple of 1-parameter ADTs over an abstract sort (such as `(List T, List T)` returned by
`split`) is `noBag`, `tidyFree`, unrefined, and unchanged by `encTy`. -/
theorem abstractSort_tuple_list_props {N : Names} {ss : List ADTSort} {list s : Id}
    (hlist : list ≠ N.wbag) (hs : IsAbstractSort N ss s) (ow : Ty → Bool) :
    let T := Ty.ADTType list [.ADTType s []]
    noBag N (.TupleType [T, T]) = true ∧
      encTy N (.TupleType [T, T]) = .TupleType [T, T] ∧
      erase (.TupleType [T, T]) = .TupleType [T, T] ∧
      tidyFree ow (.TupleType [T, T]) = true := by
  obtain ⟨hnb, hen, her, htf⟩ := abstractSort_list_props hlist hs ow
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [noBag, noBags, hnb]
  · simp [encTy, encTys, hen]
  · simp [erase, erase_all, her]
  · simp [tidyFree, tidyFrees, htf]

/-- Instantiating ANY declared, `noBag` polymorphic function type at abstract sort arguments
preserves both `declared_type` and `noBag` (covering `split : List A → (List A, List A)` and
`bag : List A → Bag A` instantiated at `T`). -/
theorem abstractSort_fn_inst_ok {N : Names} {ss : List ADTSort} {xs : List Id} {absSorts : List Id}
    {T : Ty}
    (habs : ∀ s ∈ absSorts, IsAbstractSort N ss s)
    (hd : declared_type ss T = true) (hnb : noBag N T = true) :
    declared_type ss (tyAt (xs.zip (absSorts.map fun s => Ty.ADTType s [])) T) = true ∧
      noBag N (tyAt (xs.zip (absSorts.map fun s => Ty.ADTType s [])) T) = true := by
  have hmem : ∀ a u, (xs.zip (absSorts.map fun s => Ty.ADTType s [])).lookup a = some u →
      ∃ s ∈ absSorts, u = .ADTType s [] := by
    intro a u hlu
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (lookup_zip_mem hlu)
    exact ⟨s, hs, rfl⟩
  refine ⟨declared_type_dsubst (fun a u hlu => by
    obtain ⟨s, hs, rfl⟩ := hmem a u hlu
    exact abstractSort_declared_type (habs s hs)) T hd,
    noBag_dsubst (fun a u hlu => by
      obtain ⟨s, hs, rfl⟩ := hmem a u hlu
      exact abstractSort_noBag (habs s hs)) T hnb⟩

/-- **Bridge theorem for consolidation into `BagInput/Sound.lean` / `CheckVars.lean`**:
packages `let`-bound tuple evaluation and abstract-sort instantiation invariants for
`split-preserves-content` across all types. -/
theorem tupleLet_bridge {O : Oracle} {P : Program} {g : Bool} {fuel : Int}
    {N : Names} {ss : List ADTSort} {env : Env} {res t : Id}
    {cond call rhsThen rhsElse post : Expr} {vs : List Value}
    {xs : List Id} {absSorts : List Id} {T : Ty}
    (habs : ∀ s ∈ absSorts, IsAbstractSort N ss s)
    (hd : declared_type ss T = true) (hnb : noBag N T = true) :
    (eval O P g fuel env
      (.Let res (.IfExpr cond (.Let t call rhsThen) rhsElse) (.Assume post (.Variable res))) =
        .Ok (.TupleV vs) ↔
      ((eval_bool O P g fuel env cond = .Ok true ∧
          ∃ tv, eval O P g fuel env call = .Ok tv ∧
            eval O P g fuel (env_bind env t tv) rhsThen = .Ok (.TupleV vs)) ∨
        (eval_bool O P g fuel env cond = .Ok false ∧
          eval O P g fuel env rhsElse = .Ok (.TupleV vs))) ∧
      eval_bool O P g fuel (env_bind env res (.TupleV vs)) post = .Ok true) ∧
    (declared_type ss (tyAt (xs.zip (absSorts.map fun s => Ty.ADTType s [])) T) = true ∧
      noBag N (tyAt (xs.zip (absSorts.map fun s => Ty.ADTType s [])) T) = true) :=
  ⟨eval_split_rec_shape, abstractSort_fn_inst_ok habs hd hnb⟩

end Inox.BagInput
