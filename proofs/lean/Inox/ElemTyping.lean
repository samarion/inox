/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.SetTyping
import Inox.ClosedTyping

/-!
# The typing of values depends only on what their type resolves to

A type `T` is `Fixed` in a program where the typing of values at any type that an environment
resolves to `T` is determined, and is that at `T`. Types of sets, maps, tuples and bags of such types
are such types, and so are those of the encoder's bags in the encoded program (`fixed_wrap`), whose
datatype has an invariant.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Typing Inox.SetOps

/-- The typing of values at a type that an environment makes `T0` is determined, and is that at
`T0`. -/
def Fixed (O : Oracle) (Q : Program) (T0 : Ty) : Prop :=
  ∀ tenv vars T v, O.resolve tenv T = T0 →
    O.Det (.has_type Q (.Env tenv vars) v T) (O.has_type Q (.Env [] []) v T0)

section
variable {O : Oracle} {Q : Program}

theorem lookup_size : ∀ {tenv uenv : List TypeBinding} {a b : Id} {u : Ty},
    lookup_type tenv a = some (.TypeBinding b u uenv) → sizeOf uenv < sizeOf tenv
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding c w wenv :: rest, uenv, a, b, u, h => by
    simp only [lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      simp only [List.cons.sizeOf_spec, TypeBinding.TypeBinding.sizeOf_spec]
      omega
    · have := lookup_size h
      simp only [List.cons.sizeOf_spec]
      omega

/-- `Fixed` of a type that is no type parameter, given the types that resolve to it other than type
parameters. -/
theorem fixed_of (hO : O.Sound) {T0 : Ty} (h0 : ∀ a, T0 ≠ .TypeParameter a)
    (h : ∀ tenv vars T v, (∀ a, T ≠ .TypeParameter a) → O.resolve tenv T = T0 →
      O.WF (.has_type Q (.Env tenv vars) v T) ∧
        O.has_type Q (.Env tenv vars) v T = O.has_type Q (.Env [] []) v T0) : Fixed O Q T0 := by
  have go : ∀ n tenv vars T v, sizeOf tenv < n → O.resolve tenv T = T0 →
      O.Det (.has_type Q (.Env tenv vars) v T) (O.has_type Q (.Env [] []) v T0) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro tenv vars T v hn hr
      by_cases hT : ∃ a, T = .TypeParameter a
      · obtain ⟨a, rfl⟩ := hT
        rw [hO.resolve] at hr
        simp only at hr
        split at hr
        · next y u uenv hl =>
          exact .tparam hl (ih uenv [] u v (by have := lookup_size hl; omega) hr)
        · exact absurd hr.symm (h0 a)
      · obtain ⟨hw, he⟩ := h tenv vars T v (fun a ha => hT ⟨a, ha⟩) hr
        exact he ▸ hO.det_answer hw
  exact fun tenv vars T v => go (sizeOf tenv + 1) tenv vars T v (Nat.lt_succ_self _)

theorem Fixed.wf {T0 : Ty} (h : Fixed O Q T0) {tenv : List TypeBinding} {T : Ty}
    (hr : O.resolve tenv T = T0) (vars : List Binding) (v : Value) :
    O.WF (.has_type Q (.Env tenv vars) v T) := ⟨_, h tenv vars T v hr⟩

theorem Fixed.same (hO : O.Sound) {T0 : Ty} (h : Fixed O Q T0) {tenv : List TypeBinding} {T : Ty}
    (hr : O.resolve tenv T = T0) (vars : List Binding) (v : Value) :
    O.has_type Q (.Env tenv vars) v T = O.has_type Q (.Env [] []) v T0 :=
  hO.det (h tenv vars T v hr)

theorem Fixed.nil_wf (hO : O.Sound) {T0 : Ty} (h : Fixed O Q T0) (vars : List Binding) (v : Value) :
    O.WF (.has_type Q (.Env [] vars) v T0) := h.wf (Inox.Bridge.resolve_empty hO T0) vars v

theorem fixed_set (hO : O.Sound) {A : Ty} (hA : Fixed O Q A) : Fixed O Q (.SetType A) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next U =>
    rw [hO.resolve] at hr
    simp only [Ty.SetType.injEq] at hr
    refine ⟨set_wf (hA.wf hr vars) v, Bool.eq_iff_iff.2 ?_⟩
    rw [set_iff hO (hA.wf hr vars), set_iff hO (hA.nil_wf hO [])]
    simp only [env_types, hr, Inox.Bridge.resolve_empty hO, hA.same hO hr vars]

theorem fixed_map (hO : O.Sound) {A B : Ty} (hA : Fixed O Q A) (hB : Fixed O Q B) :
    Fixed O Q (.MapType A B) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next U V =>
    rw [hO.resolve] at hr
    simp only [Ty.MapType.injEq] at hr
    refine ⟨map_wf (hA.wf hr.1 vars) (hB.wf hr.2 vars) v, Bool.eq_iff_iff.2 ?_⟩
    rw [map_iff hO (hA.wf hr.1 vars) (hB.wf hr.2 vars),
      map_iff hO (hA.nil_wf hO []) (hB.nil_wf hO [])]
    simp only [env_types, hr, Inox.Bridge.resolve_empty hO, hA.same hO hr.1 vars,
      hB.same hO hr.2 vars]

theorem bag_entries_wf {env : Env} {A : Ty} (hA : ∀ v, O.WF (.has_type Q env v A)) :
    ∀ xs, O.WF (.bag_has_type Q env xs A)
  | [] => by wf_leaf
  | .BagEntry x n :: xs => by
    have h1 := hA x
    have h2 := bag_entries_wf hA xs
    wf_of [h1, h2]

theorem bag_entries_iff (hO : O.Sound) {env : Env} {A : Ty} (hA : ∀ v, O.WF (.has_type Q env v A)) :
    ∀ {xs : List BagEntry}, O.bag_has_type Q env xs A = true ↔
      ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type Q env x A = true
  | [] => by rw [hO.bag_has_type _ _ _ _ (bag_entries_wf hA _)]; simp
  | .BagEntry x n :: xs => by
    rw [hO.bag_has_type _ _ _ _ (bag_entries_wf hA _)]
    simp only [Bool.and_eq_true, decide_eq_true_eq, bag_entries_iff hO hA, List.mem_cons,
      BagEntry.BagEntry.injEq]
    constructor
    · rintro ⟨h1, h⟩ x' n' (⟨rfl, rfl⟩ | hm)
      · exact h1
      · exact h x' n' hm
    · exact fun h => ⟨h x n (.inl ⟨rfl, rfl⟩), fun x' n' hm => h x' n' (.inr hm)⟩

/-- The values of a type of bags. -/
theorem bag_iff (hO : O.Sound) {env : Env} {A : Ty} (hA : ∀ v, O.WF (.has_type Q env v A))
    {v : Value} : O.has_type Q env v (.BagType A) = true ↔ ∃ b xs, v = .BagV b xs ∧
      erase b = erase (O.resolve (env_types env) A) ∧
      (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ O.has_type Q env x A = true) ∧
      ∃ fuel, distinct_values O Q fuel (bag_elems xs) = .Ok true := by
  rw [hO.has_type _ _ _ _ (bag_wf hA v)]
  constructor
  · intro h
    cases v <;> simp only [Bool.false_eq_true] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bag_entries_iff hO hA] at h
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨b, xs, rfl, h⟩
    simpa only [Bool.and_eq_true, decide_eq_true_eq, bag_entries_iff hO hA] using h

theorem fixed_bag (hO : O.Sound) {A : Ty} (hA : Fixed O Q A) : Fixed O Q (.BagType A) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next U =>
    rw [hO.resolve] at hr
    simp only [Ty.BagType.injEq] at hr
    refine ⟨bag_wf (hA.wf hr vars) v, Bool.eq_iff_iff.2 ?_⟩
    rw [bag_iff hO (hA.wf hr vars), bag_iff hO (hA.nil_wf hO [])]
    simp only [env_types, hr, Inox.Bridge.resolve_empty hO, hA.same hO hr vars]

end

section
variable {O : Oracle} {P : Program} {N : Names} {inv bi eq : Id}

/-- A tree that is of the datatype of trees where its elements are of `A` is also of it where they
are of `A2`, where the values of `A` are and both resolve to the same type. -/
theorem tree_move (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') (hN : N.Distinct)
    (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P)
    {tys tys2 : List TypeBinding} {A A2 : Ty} (hr : O.resolve tys A = O.resolve tys2 A2)
    (hA : ∀ v, O.has_type P (.Env tys []) v A = true → O.Det (.has_type P (.Env tys2 []) v A2) true)
    (t : Value) {tys' : List TypeBinding} {B : Ty} {bs : List Binding} (hu : Under N tys A tys' B)
    (h : O.has_type P (.Env tys' bs) t (.ADTType N.bag [B]) = true)
    {tys2' : List TypeBinding} {B2 : Ty} (bs2 : List Binding) (hu2 : Under N tys2 A2 tys2' B2) :
    O.Det (.has_type P (.Env tys2' bs2) t (.ADTType N.bag [B2])) true := by
  have he : erase_all (O.resolve_all tys' [B]) = erase_all (O.resolve_all tys2' [B2]) := by
    rw [under_resolve_all hO hu, under_resolve_all hO hu2]
    simp only [hO.resolve_all, hr]
  rcases typed_step hO hT hN hP hS hC hu h with
    rfl | ⟨v, n, rfl, hv, hn⟩ | ⟨op, a, b, bs1, bs3, rfl, h1, h2⟩
  · have hinvd := inv_det (O := O) hN hP hS [B2] tys2'
      (v := .ADTV N.leaf (erase_all (O.resolve_all tys' [B])) []) (.inr (.inl ⟨_, rfl⟩))
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hsort, hleaf⟩ := hS
    exact Oracle.Det.adt hleaf hsort he.symm Oracle.Det.params_nil
      (fun f hf => by cases hf; exact hinvd)
  · have hinvd := inv_det (O := O) hN hP hS [B2] tys2'
      (v := .ADTV N.elem (erase_all (O.resolve_all tys' [B])) [v, .IntV n])
      (.inr (.inr ⟨_, _, _, rfl, hn⟩))
    have hx := under_det hu2.step (hA v hv)
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, -, helem⟩ := hP
    obtain ⟨-, hsort, -⟩ := hS
    exact Oracle.Det.adt helem hsort he.symm
      (Oracle.Det.params_cons hx (Oracle.Det.params_cons Oracle.Det.int Oracle.Det.params_nil))
      (fun f hf => by cases hf; exact hinvd)
  · have hinvd := inv_det (O := O) hN hP hS [B2] tys2'
      (v := .ADTV N.node (erase_all (O.resolve_all tys' [B])) [.IntV op, a, b]) (.inl ⟨_, _, rfl⟩)
    have d1 := tree_move hO hT hN hP hS hC hr hA a hu.step h1 [.Binding N.op (.IntV op)] hu2.step
    have d2 := tree_move hO hT hN hP hS hC hr hA b hu.step h2
      [.Binding N.left a, .Binding N.op (.IntV op)] hu2.step
    cases P with
    | Program fs cs ss is eqs ft =>
    obtain ⟨-, hnode, -⟩ := hP
    obtain ⟨-, hsort, -⟩ := hS
    exact Oracle.Det.adt hnode hsort he.symm
      (Oracle.Det.params_cons Oracle.Det.int (Oracle.Det.params_cons d1
        (Oracle.Det.params_cons d2 Oracle.Det.params_nil)))
      (fun f hf => by cases hf; exact hinvd)
termination_by sizeOf t

open Classical in
/-- `tree_move` for the encoder's bags. -/
theorem wrap_move (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') (hN : N.Distinct)
    (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P) (hW : HasWrap N eq P)
    (hCw : OnlyWrap N P) {tys tys2 : List TypeBinding} {A A2 : Ty}
    (hr : O.resolve tys A = O.resolve tys2 A2)
    (hA : ∀ v, O.has_type P (.Env tys []) v A = true → O.Det (.has_type P (.Env tys2 []) v A2) true)
    {v : Value} {bs : List Binding}
    (h : O.has_type P (.Env tys bs) v (.ADTType N.wbag [A]) = true) (bs2 : List Binding) :
    O.Det (.has_type P (.Env tys2 bs2) v (.ADTType N.wbag [A2])) true := by
  obtain ⟨c, tps, vs, rfl⟩ := adt_of_typed hO hT h
  have hSo := hT.so hO
  rw [hSo.has_type _ _ _ _ (hT.wf (q := .has_type _ _ _ _) h)] at h
  have hP0 := hP
  have hS0 := hS
  have hC0 := hC
  cases P with
  | Program fs cs ss is eqs ft =>
  obtain ⟨hwrap, hwbag⟩ := hW
  simp only [hwbag, env_types] at h
  split at h
  · next k s2 fields hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, htp⟩, hps, -⟩ := h
    have htp := of_decide_eq_true htp
    subst hs htp
    obtain rfl := hCw c k fields hc
    rw [hwrap] at hc
    cases hc
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hps)] at hps
    cases vs with
    | nil => simp at hps
    | cons t rest =>
    simp only [Bool.and_eq_true] at hps
    obtain ⟨ht, hr'⟩ := hps
    rw [hSo.params_have_types _ _ _ _ (hT.wf (q := .params_have_types _ _ _ _) hr')] at hr'
    cases rest with
    | cons _ _ => simp at hr'
    | nil =>
    have d := tree_move hO hT hN hP0 hS0 hC0 hr hA t (.step .base) ht [] (.step .base)
    exact Oracle.Det.adt hwrap hwbag (by simp only [env_types, hO.resolve_all, hr])
      (Oracle.Det.params_cons d Oracle.Det.params_nil) (fun f hf => by cases hf)
  · simp at h

/-- The type of the encoder's bags of a type whose typing depends only on what it resolves to. -/
theorem fixed_wrap (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') (hN : N.Distinct)
    (hP : HasBags N P) (hS : HasSort N inv bi P) (hC : OnlyTrees N P) (hW : HasWrap N eq P)
    (hCw : OnlyWrap N P) {A : Ty} (hA : Fixed O P A) : Fixed O P (.ADTType N.wbag [A]) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hT' hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT' _)
  · next s args =>
    rw [hO.resolve] at hr
    simp only [Ty.ADTType.injEq] at hr
    obtain ⟨rfl, hr⟩ := hr
    cases args with
    | nil => rw [hO.resolve_all] at hr; cases hr
    | cons U rest =>
    cases rest with
    | cons _ _ => rw [hO.resolve_all] at hr; dsimp only at hr; rw [hO.resolve_all] at hr; simp at hr
    | nil =>
    rw [hO.resolve_all] at hr
    simp only [List.cons.injEq] at hr
    obtain ⟨hr, -⟩ := hr
    have e : O.resolve tenv U = O.resolve [] A := by rw [hr, Inox.Bridge.resolve_empty hO]
    have w := wrap_wf hO hN hP hS hC hW hCw (hA.wf hr []) v vars
    refine ⟨w, Bool.eq_iff_iff.2 ⟨fun h => hO.det (wrap_move hO hT hN hP hS hC hW hCw e
      (fun v hv => ?_) h []), fun h => hO.det (wrap_move hO hT hN hP hS hC hW hCw e.symm
      (fun v hv => ?_) h vars)⟩⟩
    · exact hO.det_true (hA.nil_wf hO [] v) ((hA.same hO hr [] v).symm.trans hv)
    · exact hO.det_true (hA.wf hr [] v) ((hA.same hO hr [] v).trans hv)

end

section
variable {O : Oracle} {Q : Program}

theorem fixed_tuple_nil (hO : O.Sound) : Fixed O Q (.TupleType []) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next Us =>
    cases Us with
    | cons _ _ => rw [hO.resolve] at hr; dsimp only at hr; rw [hO.resolve_all] at hr; simp at hr
    | nil =>
      have w : ∀ env, O.WF (.has_type Q env v (.TupleType [])) := fun env => by
        cases v
        case TupleV vs =>
          have w : O.WF (.have_types Q env vs []) := by cases vs <;> wf_leaf
          wf_of [w]
        all_goals wf_leaf
      refine ⟨w _, ?_⟩
      rw [hO.has_type _ _ _ _ (w _), hO.has_type _ _ _ _ (w _)]
      cases v <;> try rfl
      rename_i vs
      dsimp only
      rw [hO.have_types _ _ _ _ (by cases vs <;> wf_leaf),
        hO.have_types _ _ _ _ (by cases vs <;> wf_leaf)]

theorem fixed_tuple_cons (hO : O.Sound) {A : Ty} {As : List Ty} (hA : Fixed O Q A)
    (hr' : Fixed O Q (.TupleType As)) : Fixed O Q (.TupleType (A :: As)) := by
  refine fixed_of hO (fun a => by simp) fun tenv vars T v hT hr => ?_
  cases T <;> try (rw [hO.resolve] at hr; simp at hr; done)
  · exact absurd rfl (hT _)
  · next Us =>
    cases Us with
    | nil => rw [hO.resolve] at hr; dsimp only at hr; rw [hO.resolve_all] at hr; simp at hr
    | cons U Us =>
      rw [hO.resolve] at hr
      dsimp only at hr
      rw [hO.resolve_all] at hr
      simp only [Ty.TupleType.injEq, List.cons.injEq] at hr
      have hr2 : O.resolve tenv (.TupleType Us) = .TupleType As := by rw [hO.resolve]; dsimp only; rw [hr.2]
      have parts : ∀ (env : Env) (t : Ty) (ts : List Ty), (∀ v, O.WF (.has_type Q env v t)) →
          (∀ v, O.WF (.has_type Q env v (.TupleType ts))) →
          O.WF (.has_type Q env v (.TupleType (t :: ts))) ∧
            O.has_type Q env v (.TupleType (t :: ts)) = match v with
              | .TupleV (u :: us) => O.has_type Q env u t && O.has_type Q env (.TupleV us) (.TupleType ts)
              | _ => false := by
        intro env t ts h1 h2
        cases v
        case TupleV vs =>
          cases vs with
          | nil =>
            have w0 : O.WF (.have_types Q env [] (t :: ts)) := by wf_leaf
            have w : O.WF (.has_type Q env (.TupleV []) (.TupleType (t :: ts))) := by wf_of [w0]
            exact ⟨w, by rw [hO.has_type _ _ _ _ w]; dsimp only; rw [hO.have_types _ _ _ _ w0]⟩
          | cons u us =>
            have hv := h2 (.TupleV us)
            have w := Oracle.WF.have_types_cons (h1 u) (by
              refine hO.wf_sub' hv _ ?_
              have e := hO.has_type _ _ _ _ hv
              simp only at e
              simp only [Oracle.rhsWith, Oracle.answer, e, flipAt]
              cases O.have_types Q env us ts <;> simp)
            have w' : O.WF (.has_type Q env (.TupleV (u :: us)) (.TupleType (t :: ts))) := by
              wf_of [w]
            refine ⟨w', ?_⟩
            dsimp only
            rw [hO.has_type _ _ _ _ w', hO.has_type _ _ _ _ hv]
            dsimp only
            rw [hO.have_types _ _ _ _ w]
        all_goals exact ⟨by wf_leaf, by rw [hO.has_type _ _ _ _ (by wf_leaf)]⟩
      have p1 := parts (.Env tenv vars) U Us (hA.wf hr.1 vars) (hr'.wf hr2 vars)
      have p2 := parts (.Env [] []) A As (hA.nil_wf hO []) (hr'.nil_wf hO [])
      refine ⟨p1.1, ?_⟩
      rw [p1.2, p2.2]
      cases v <;> try rfl
      rename_i vs
      cases vs with
      | nil => rfl
      | cons u us => simp only [hA.same hO hr.1 vars, hr'.same hO hr2 vars]

end

end Inox.Encoded
