/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.Held
public import Inox.Truth
import all Inox.FEval
import all Inox.Semantics

@[expose] public section

/-!
# Held expressions on a graph

A held expression (`heldE B`, `Inox/Joined/HeldExpr.lean`) calls only the functions of `B` and applies
no function value, so it has the same value on every graph that answers none of these
(`held_graph`). The graph that the constraints of a program with quotients are read with answers the
functions that read representations: the invariants and the predicates of refinements that are held
without these have the values on it that they have in the semantics (`invsOn_of_heldOk`,
`refsOn_value`), and their truth on it is their truth in the semantics (`truth_held`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.FMono

section
variable {A A' : Asm} {G G' : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor}
  {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
  {B : List Id} {n : Int}

local notation "P" => Program.Program fs cs ss is eqs ft
local notation "F" => fevalA A' G' O P n

theorem held_body (hB : heldFuns fs B = true) {f g : Id} {tps ps pts r} {body : Expr}
    (hf : B.contains f = true) (hl : lookup_fun fs f = .Ok (.FunDef g tps ps pts r body)) :
    heldE B body = true := by
  have := List.all_eq_true.mp hB f (List.contains_iff_mem.mp hf)
  simpa [hl] using this

macro "graph_auto" : tactic => `(tactic| repeat' (first
  | exact Sub.refl _
  | exact Sub.stuck _
  | exact Sub.oof _
  | exact ih _ (by omega) (by simp only [he]) _
  | exact hcall _ (by simp only [he]) _ _ _
  | exact and_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | exact or_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _
  | sub_step (ih _ (by omega) (by simp only [he]) _)
  | sub_step (bool_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (int_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (set_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (bag_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (rm_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (string_graph (ih _ (by omega) (by simp only [he]) _))
  | sub_step (list_graph fun a ha =>
      ih a (by have := List.sizeOf_lt_of_mem ha; omega) (heldL_mem (by simp only [he]) ha) _)
  | sub_step (bag_entries_graph _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (map_entries_graph _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      have h2 := heldP_mem (B := B) (by simp only [he]) hm
      exact ⟨ih k (by omega) h2.1 _, ih c (by omega) h2.2 _⟩)
  | sub_step (hcall _ (by simp only [he]) _ _ _)
  | exact construct_graph hI hcall _ _ _ _
  | sub_step (construct_graph hI hcall _ _ _ _)
  | (split <;> rename_i heq <;> (try rw [heq]) <;> try dsimp only)
  | (exfalso; omega)))

end

section
variable {Gs : Graph} {O : Oracle} {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
  {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}

local notation "P" => Program.Program fs cs ss is eqs ft

/-- A held expression has the value without a graph that it has on the graph. -/
theorem value_held (h : heldOk fs ss = true) (hG : HeldOn Gs fs) {E : Env} {p : Expr}
    (hp : heldE (heldSet fs) p = true) {fuel : Int} {v : Value}
    (he : feval Gs O P fuel E p = .Ok v) : feval noGraph O P fuel E p = .Ok v := by
  simp only [heldOk, Bool.and_eq_true] at h
  exact held_graph h.1 h.2 hG (fun _ _ => rfl) hp he

end

end Inox.Joined
