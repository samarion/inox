/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Unused.Fuel
import Inox.Unused.Equiv
import Inox.Unused.Untyped
import Inox.EquivSymm

/-!
# The definitions of the questions in two programs

`Reached C P q` says that the question `q` about `P` only reaches shared definitions, by its types,
expressions and environments. It says nothing of the values that a question of types asks about, as
quantifiers range over all values: those that reach other definitions are untyped (`untyped`).
`rhs_same` proves that the definition of a question gives the same answer in both programs,
where the answers it consults are the same (`SameAnswers`).
-/

namespace Inox.Unused
open Inox.Semantics

variable {C : Reach} {O : Oracle} {S : Question → Question → Prop} {P Q : Program}
  {qa qa' : Question → Bool}

/-- The question about the program `Q` instead. -/
def onProg (Q : Program) : Question → Question
  | .has_type _ env v t => .has_type Q env v t
  | .holds _ env p => .holds Q env p
  | .invariant_holds _ f args tenv v => .invariant_holds Q f args tenv v
  | .function_has_type _ env f ts t => .function_has_type Q env f ts t
  | .pi_has_type _ env f ps t => .pi_has_type Q env f ps t
  | .function_terminates _ env f ts => .function_terminates Q env f ts
  | .pi_terminates _ env f ps => .pi_terminates Q env f ps
  | .sigma_has_type _ env vs ps t => .sigma_has_type Q env vs ps t
  | .have_types _ env vs ts => .have_types Q env vs ts
  | .params_have_types _ env vs ps => .params_have_types Q env vs ps
  | .all_have_type _ env vs t => .all_have_type Q env vs t
  | .bag_has_type _ env xs t => .bag_has_type Q env xs t
  | .map_has_type _ env xs t u => .map_has_type Q env xs t u
  | .assumption_holds _ env p => .assumption_holds Q env p
  | .assumption_fails _ env p => .assumption_fails Q env p
  | .prop_holds _ env p => .prop_holds Q env p
  | .prop_fails _ env p => .prop_fails Q env p
  | .fails _ env p => .fails Q env p
  | .ext_equal _ a b => .ext_equal Q a b

/-- The values of the type in the environment only reach shared definitions. -/
def EnvT (C : Reach) (t : Ty) (env : Env) : Prop :=
  RD C (TyOk C (env_types env)) t ∧ Vars C (fun x => occurs_free_type x t) (env_vars env)
/-- `EnvT` of a list of types. -/
def EnvTs (C : Reach) (ts : List Ty) (env : Env) : Prop :=
  RDs C (TyOk C (env_types env)) ts ∧ Vars C (fun x => occurs_free_types x ts) (env_vars env)
/-- `EnvT` of the types of parameters. -/
def EnvTps (C : Reach) (ps : List Param) (env : Env) : Prop :=
  RDps C (TyOk C (env_types env)) ps ∧ Vars C (fun x => occurs_free_params x ps) (env_vars env)

/-- The question about `P` only reaches shared definitions, apart from the values whose type it
asks. -/
def Reached (C : Reach) (P : Program) : Question → Prop
  | .has_type P' env _ t | .all_have_type P' env _ t | .bag_has_type P' env _ t => P' = P ∧ EnvT C t env
  | .map_has_type P' env _ t u => P' = P ∧ EnvT C t env ∧ EnvT C u env
  | .sigma_has_type P' env _ ps t => P' = P ∧ EnvT C (.SigmaType ps t) env
  | .have_types P' env _ ts => P' = P ∧ EnvTs C ts env
  | .params_have_types P' env _ ps => P' = P ∧ EnvTps C ps env
  | .function_has_type _ _ _ _ _ | .pi_has_type _ _ _ _ _ | .function_terminates _ _ _ _
  | .pi_terminates _ _ _ _ => False
  | .invariant_holds P' f args tenv v =>
    P' = P ∧ C.fn f ∧ RDat C (TyOk C tenv) (C.fnDom f) args ∧ RV C v
  | .holds P' env p | .fails P' env p | .assumption_holds P' env p | .assumption_fails P' env p
  | .prop_holds P' env p | .prop_fails P' env p => P' = P ∧ EnvR C p env
  | .ext_equal P' a b => P' = P ∧ RV C a ∧ RV C b ∧ (C.ext ∨ C.noFunEq)

/-- The values whose type the question asks only reach shared definitions. -/
def ValuesR (C : Reach) : Question → Prop
  | .has_type _ _ v _ => RV C v
  | .all_have_type _ _ vs _ | .sigma_has_type _ _ vs _ _ | .have_types _ _ vs _
  | .params_have_types _ _ vs _ => ∀ v ∈ vs, RV C v
  | .bag_has_type _ _ xs _ => BagR C xs
  | .map_has_type _ _ xs _ _ => MapR C xs
  | _ => True

theorem reached_onProg {q : Question} (h : Reached C P q) : Reached C Q (onProg Q q) := by
  cases q <;> simp only [Reached, onProg] at h ⊢ <;> exact ⟨trivial, h.2⟩

theorem onProg_onProg {q : Question} (h : Reached C P q) : onProg P (onProg Q q) = q := by
  cases q <;> simp only [Reached, onProg] at h ⊢ <;> rw [h.1]

theorem valuesR_onProg {q : Question} : ValuesR C (onProg Q q) ↔ ValuesR C q := by
  cases q <;> exact Iff.rfl

theorem exists_not {α : Type} {R : α → Prop} {xs : List α} (h : ¬∀ x ∈ xs, R x) :
    ∃ x ∈ xs, ¬R x := by
  obtain ⟨x, h⟩ := Classical.not_forall.1 h
  obtain ⟨hx, h⟩ := Classical.not_imp.1 h
  exact ⟨x, hx, h⟩

/-- **A question of the type of values that reach definitions that aren't shared is determined to
be `false`.** -/
theorem reached_untyped (hO : O.SoundRest) (hA : C.Agree P Q) {q : Question} (h : Reached C P q)
    (hv : ¬ValuesR C q) : O.DetC S q false := by
  have hl : ∀ {vs : List Value}, (¬∀ v ∈ vs, RV C v) → ∃ v ∈ vs, Untyped C O S P v := fun h =>
    let ⟨v, hv, h⟩ := exists_not h
    ⟨v, hv, untyped hO hA h⟩
  cases q <;> simp only [ValuesR, not_true_eq_false, Reached] at h hv
  case has_type => rw [h.1]; exact untyped hO hA hv _ _ h.2.1
  case all_have_type => rw [h.1]; exact all_untyped h.2.1 (hl hv)
  case have_types => rw [h.1]; exact list_untyped h.2.1 (hl hv)
  case params_have_types => rw [h.1]; exact params_untyped h.2.1 (hl hv)
  case sigma_has_type =>
    rw [h.1]
    have := h.2.1
    simp only [RD] at this
    exact sigma_untyped this.1 this.2 (hl hv)
  case bag_has_type =>
    rw [h.1]
    refine bag_untyped h.2.1 (Classical.byContradiction fun hc => hv fun v n hm => ?_)
    exact Classical.byContradiction fun hr => hc ⟨v, n, hm, untyped hO hA hr⟩
  case map_has_type =>
    rw [h.1]
    refine map_untyped h.2.1.1 h.2.2.1 (Classical.byContradiction fun hc => hv fun k v hm => ?_)
    exact ⟨Classical.byContradiction fun hr => hc ⟨k, v, hm, .inl (untyped hO hA hr)⟩,
      Classical.byContradiction fun hr => hc ⟨k, v, hm, .inr (untyped hO hA hr)⟩⟩

/-! ## Same definitions -/

/-- The questions that only reach shared definitions have the same answers, and values that reach
others have none of their types. -/
structure SameAnswers (C : Reach) (P Q : Program) (qa qa' : Question → Bool) : Prop where
  same : ∀ r, Reached C P r → qa r = qa' (onProg Q r)
  untyped : ∀ r, Reached C P r → ¬ValuesR C r → qa r = false

theorem SameAnswers.assumptions (h : SameAnswers C P Q qa qa') : SameAssumptions C P Q qa qa' :=
  fun env p hp => ⟨h.same (.assumption_holds P env p) ⟨rfl, hp⟩,
    h.same (.assumption_fails P env p) ⟨rfl, hp⟩⟩

/-- A type question that is answered `true` asks of values that only reach shared definitions. -/
theorem SameAnswers.values (h : SameAnswers C P Q qa qa') {r : Question} (hr : Reached C P r)
    (ht : qa r = true) : ValuesR C r :=
  Classical.byContradiction fun hv => by rw [h.untyped r hr hv] at ht; cases ht

theorem distinct_values_same (hO : O.SoundRest) (hA : C.Agree P Q) {n : Int} : ∀ {xs : List Value},
    (∀ x ∈ xs, RV C x) → distinct_values O P n xs = distinct_values O Q n xs
  | [], _ => by rw [distinct_values, distinct_values]
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hs := fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [distinct_values, distinct_values, distinct_values_same hO hA hs,
      set_contains_same hO fun y hy => value_eq_same' hO hA n y x (hs y hy) hx]

theorem bag_elems_RV : ∀ {xs : List BagEntry}, BagR C xs → ∀ x ∈ bag_elems xs, RV C x
  | [], _, x, h => by simp [bag_elems] at h
  | .BagEntry y n :: xs, hx, x, h => by
    rw [bag_elems] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact hx _ n List.mem_cons_self
    · exact bag_elems_RV hx.tail x h

theorem map_keys_RV : ∀ {xs : List MapEntry}, MapR C xs → ∀ x ∈ map_keys xs, RV C x
  | [], _, x, h => by simp [map_keys] at h
  | .MapEntry y w :: xs, hx, x, h => by
    rw [map_keys] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact (hx _ w List.mem_cons_self).1
    · exact map_keys_RV hx.tail x h

section
variable (hq : SameAnswers C P Q qa qa')
include hq

theorem value_holds_same {v : Value} (h : RV C v) :
    value_holds_with O qa P v = value_holds_with O qa' Q v := by
  cases v <;> simp only [value_holds_with]
  exact hq.same (.prop_holds P _ _) ⟨rfl, RV_prop'.1 h⟩

theorem value_fails_same {v : Value} (h : RV C v) :
    value_fails_with O qa P v = value_fails_with O qa' Q v := by
  cases v <;> simp only [value_fails_with]
  exact hq.same (.prop_fails P _ _) ⟨rfl, RV_prop'.1 h⟩

theorem prop_lists_same {env : Env} : ∀ {es : List Expr}, (∀ e ∈ es, EnvR C e env) →
    all_hold_with O qa P env es = all_hold_with O qa' Q env es ∧
    some_holds_with O qa P env es = some_holds_with O qa' Q env es ∧
    some_fails_with O qa P env es = some_fails_with O qa' Q env es ∧
    all_fail_with O qa P env es = all_fail_with O qa' Q env es
  | [], _ => by simp only [all_hold_with, some_holds_with, some_fails_with, all_fail_with, and_self]
  | e :: es, h => by
    have he := h e List.mem_cons_self
    obtain ⟨h1, h2, h3, h4⟩ := prop_lists_same (es := es) fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hh : qa (.holds P env e) = qa' (.holds Q env e) := hq.same (.holds P env e) ⟨rfl, he⟩
    have hf : qa (.fails P env e) = qa' (.fails Q env e) := hq.same (.fails P env e) ⟨rfl, he⟩
    simp only [all_hold_with, some_holds_with, some_fails_with, all_fail_with, h1, h2, h3, h4,
      hh, hf, and_self]

variable (hx : C.ext ∨ C.noFunEq)
include hx

theorem all_ext_equal_same : ∀ {xs ys : List Value}, (∀ x ∈ xs, RV C x) → (∀ y ∈ ys, RV C y) →
    all_ext_equal_with O qa P xs ys = all_ext_equal_with O qa' Q xs ys
  | [], [], _, _ => by rw [all_ext_equal_with, all_ext_equal_with]
  | [], _ :: _, _, _ => by simp only [all_ext_equal_with]
  | _ :: _, [], _, _ => by rw [all_ext_equal_with, all_ext_equal_with]
  | x :: xs, y :: ys, h1, h2 => by
    rw [all_ext_equal_with, all_ext_equal_with,
      hq.same (.ext_equal P x y) ⟨rfl, h1 x List.mem_cons_self, h2 y List.mem_cons_self, hx⟩,
      all_ext_equal_same (xs := xs) (fun a ha => h1 a (List.mem_cons_of_mem _ ha))
        fun a ha => h2 a (List.mem_cons_of_mem _ ha)]
    rfl

theorem ext_member_same {v : Value} (hv : RV C v) : ∀ {xs : List Value}, (∀ x ∈ xs, RV C x) →
    ext_member_with O qa P xs v = ext_member_with O qa' Q xs v
  | [], _ => by rw [ext_member_with, ext_member_with]
  | x :: xs, h => by
    rw [ext_member_with, ext_member_with,
      hq.same (.ext_equal P v x) ⟨rfl, hv, h x List.mem_cons_self, hx⟩,
      ext_member_same hv (xs := xs) fun a ha => h a (List.mem_cons_of_mem _ ha)]
    rfl

theorem ext_subset_same {ys : List Value} (hy : ∀ y ∈ ys, RV C y) : ∀ {xs : List Value},
    (∀ x ∈ xs, RV C x) → ext_subset_with O qa P xs ys = ext_subset_with O qa' Q xs ys
  | [], _ => by rw [ext_subset_with, ext_subset_with]
  | x :: xs, h => by
    rw [ext_subset_with, ext_subset_with, ext_member_same hq hx (h x List.mem_cons_self) hy,
      ext_subset_same hy (xs := xs) fun a ha => h a (List.mem_cons_of_mem _ ha)]

end

end Inox.Unused
