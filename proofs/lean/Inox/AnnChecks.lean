/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.ValueEncodes

/-!
# The annotations of values that check

`ann_of_checks`: a value that `value_checks` accepts at a type of `D` has the annotation `Ann`, where
`D` holds of the parts of its types (`AnnHooks`), and gives the conditions of `Ann` that the check
doesn't decide: the encodings of the datatypes, the kinds of the elements of bags, the encodings of
propositions, and of closures and the types of their captured values.
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags

section
variable {O : Oracle} {P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig} {K : EncCfg}
  {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes} {gt : List Instance} {L : List LambdaEntry}
  {Q : Ty → Value → Prop}
  {QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop}

/-- What `ann_of_checks` takes of the types `D`: the parts of types of `D` are of `D`, and the values
that check at them have what `Ann` asks beyond the check. -/
structure AnnHooks (O : Oracle) (P : Program) (N : Names) (R : Nat → Value → Value → Prop)
    (E : Nat → Value → Value → Bool) (T0 : Nat → Ty) (Ko : Value → Prop) (S : Sig) (K : EncCfg)
    (fs : List FunDef) (cs : List Constructor) (ss : List ADTSort) (is' : List Interpretation)
    (eqv : FunctionEquality) (ft : FunctionTypes) (gt : List Instance) (L : List LambdaEntry)
    (Q : Ty → Value → Prop)
    (QL : List Param → Expr → List Param → List TypeBinding → List Param → Expr → List TypeBinding → Prop)
    (D : Ty → Prop) : Prop where
  tuple : ∀ ts, D (.TupleType ts) → ∀ t ∈ ts, D t
  adt : ∀ s tps c fts, D (.ADTType s tps) → field_types cs ss s tps c = some fts →
    ∀ t ∈ erase_all fts, D t
  adtEnc : ∀ s tps, D (.ADTType s tps) →
    (encTys N (erase_all tps) = erase_all tps ∨ noBags N (erase_all tps) = true) ∧
      (K.gen s = true → noBags N (erase_all tps) = true)
  set : ∀ u, D (.SetType u) → D u ∧ (encTy N (erase u) = erase u ∨ noBag N (erase u) = true)
  bag : ∀ u t xs, D (.BagType u) →
    value_checks O (Pin fs cs ss is' eqv ft) gt L (.BagType u) (.BagV t xs) = true →
    D u ∧ K.elemOk u = true ∧ erase t = erase (T0 (K.bag (erase u)))
  map : ∀ k w, D (.MapType k w) → D k ∧ D w ∧
    (encTy N (erase k) = erase k ∨ noBag N (erase k) = true) ∧
    (encTy N (erase w) = erase w ∨ noBag N (erase w) = true)
  refine : ∀ x u p, D (.RefinementType x u p) → D u
  prop : ∀ e env, D .PropType →
    value_checks O (Pin fs cs ss is' eqv ft) gt L .PropType (.PropV e env) = true →
    ∃ v', Rel O P N R E T0 Ko S .prop (.PropV e env) v' ∧ Q .PropType v'
  closure : ∀ ts u ps b tys vars, D (.FunctionType ts u) →
    value_checks O (Pin fs cs ss is' eqv ft) gt L (.FunctionType ts u)
      (.ClosureV ps b (.Env tys vars)) = true →
    (pure_expr b = true → ∀ c, ctx_bound c vars = true →
        captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
        gapFree N K (.Lambda ps b) = true ∧
        bagsOk K (Pin fs cs ss is' eqv ft) gt (env_subst O tys) c (.Lambda ps b) = true ∧
        ∃ Te : Nat → Ty → Prop, TysAt O N Te T0 tys (encTBs N tys) ∧ Fit N S Te K cs ss gt (env_subst O tys) ∧
        (S.cmpArgs (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps)))) = true →
          ArgTy S N (fun i T => T = T0 i) (erase (O.resolve tys (.TupleType (param_types ps))))
            (.tuple (kindsOf K (erase_all (subst_types (env_subst O tys) (param_types ps))))))) ∧
      LamEnc O N S T0 K (Pin fs cs ss is' eqv ft) gt L QL ps b tys ∧
      ∀ c x t, ctx_bound c vars = true → captured_typed O (Pin fs cs ss is' eqv ft) gt L c [] vars = true →
        occurs_free x (.Lambda ps b) = true → ctx_type c x = some t → D (erase t)

private theorem lookup_size : ∀ {vars : List Binding} {x : Id} {a : Value},
    lookup_var vars x = .Ok a → sizeOf a < sizeOf vars
  | [], _, _, h => by simp [lookup_var] at h
  | .Binding y w :: rest, x, a, h => by
    simp only [lookup_var] at h
    split at h
    · cases h; simp; omega
    · have := lookup_size h; simp; omega

private theorem prim_base {v : Value} {t : Ty} (h : prim_has_type v t = true) : base_value t v = true := by
  cases t <;> cases v <;> simp_all [prim_has_type, base_value]

/-- **A value that checks at a type of `D` has the annotation `Ann`.** -/
theorem ann_of_checks {D : Ty → Prop}
    (hH : AnnHooks O P N R E T0 Ko S K fs cs ss is' eqv ft gt L Q QL D) :
    ∀ (n : Nat) (v : Value), sizeOf v < n → ∀ (m : Nat) (t : Ty), sizeOf t < m → D t →
      value_checks O (Pin fs cs ss is' eqv ft) gt L t v = true →
      Ann O P N R E T0 Ko S K fs cs ss is' eqv ft gt L Q QL t v := by
  intro n
  induction n with
  | zero => intro v hv; omega
  | succ n ihn =>
  intro v hv m
  induction m with
  | zero => intro t ht; omega
  | succ m ihm =>
  intro t ht hD hc
  have hrec : ∀ (w : Value), sizeOf w < sizeOf v → ∀ u, D u →
      value_checks O (Pin fs cs ss is' eqv ft) gt L u w = true →
      Ann O P N R E T0 Ko S K fs cs ss is' eqv ft gt L Q QL u w :=
    fun w hw u hu hcu => ihn w (by omega) _ u (Nat.lt_succ_self _) hu hcu
  cases t with
  | TupleType ts =>
    cases v with
    | TupleV xs =>
      simp only [value_checks] at hc
      obtain ⟨-, hcs⟩ := values_check_mem hc
      refine .tuple ts xs fun p hp => hrec p.2 ?_ p.1 (hH.tuple ts hD p.1 (List.of_mem_zip hp).1) (hcs p hp)
      have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).2
      simp only [Value.TupleV.sizeOf_spec]; omega
    | _ => simp [value_checks] at hc
  | ADTType s tps =>
    cases v with
    | ADTV c vtps xs =>
      have hc0 := hc
      simp only [value_checks] at hc
      cases hft : field_types cs ss s tps c with
      | none => simp [hft] at hc
      | some fts =>
        simp only [hft, Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, hcs⟩ := hc
        obtain ⟨-, hcs⟩ := values_check_mem hcs
        obtain ⟨hn, hg⟩ := hH.adtEnc s tps hD
        refine .adt s tps c _ xs hn hg fun fts' hft' p hp => ?_
        rw [hft] at hft'; cases hft'
        refine hrec p.2 ?_ p.1 (hH.adt s tps c fts hD hft p.1 (List.of_mem_zip hp).1) (hcs p hp)
        have := List.sizeOf_lt_of_mem (List.of_mem_zip hp).2
        simp only [Value.ADTV.sizeOf_spec]; omega
    | _ => simp [value_checks] at hc
  | PropType =>
    cases v with
    | PropV e env => exact .prop e env (hH.prop e env hD hc)
    | _ => simp [value_checks] at hc
  | SetType u =>
    cases v with
    | SetV a xs =>
      have hc0 := hc
      simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨he, hcs⟩, -⟩ := hc
      obtain ⟨hu, hn⟩ := hH.set u hD
      refine .set u a xs (by rw [he]; exact hn) fun x hx => hrec x ?_ u hu (all_checks_mem hcs x hx)
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.SetV.sizeOf_spec]; omega
    | _ => simp [value_checks] at hc
  | BagType u =>
    cases v with
    | BagV a xs =>
      have hc0 := hc
      simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨-, -⟩, hcs⟩, -⟩ := hc
      obtain ⟨hu, hok, ht⟩ := hH.bag u a xs hD hc0
      refine .bag u a xs hok ht fun x k hx => hrec x ?_ u hu (bag_check_mem hcs x k hx).2
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.BagV.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at this ⊢; omega
    | _ => simp [value_checks] at hc
  | MapType k w =>
    cases v with
    | MapV ka wa xs d =>
      simp only [value_checks, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hka, hwa⟩, hcs, hd⟩, -⟩ := hc
      obtain ⟨hk, hw, hnk, hnw⟩ := hH.map k w hD
      refine .map k w ka wa xs d (by rw [hka]; exact hnk) (by rw [hwa]; exact hnw)
        (fun a b hx => hrec a ?_ k hk (map_checks_mem hcs a b hx).1)
        (fun a b hx => hrec b ?_ w hw (map_checks_mem hcs a b hx).2)
        (hrec d (by simp only [Value.MapV.sizeOf_spec]; omega) w hw hd)
      · have := List.sizeOf_lt_of_mem hx
        simp only [Value.MapV.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega
      · have := List.sizeOf_lt_of_mem hx
        simp only [Value.MapV.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at this ⊢; omega
    | _ => simp [value_checks] at hc
  | RefinementType x u p =>
    simp only [value_checks] at hc
    refine .refine x u p v (ihm u ?_ (hH.refine x u p hD) hc)
    simp only [Ty.RefinementType.sizeOf_spec] at ht; omega
  | FunctionType ts u =>
    cases v with
    | ClosureV ps b env =>
      obtain ⟨tys, vars⟩ := env
      obtain ⟨hpure, hlam, hD'⟩ := hH.closure ts u ps b tys vars hD hc
      refine .closure ts u ps b tys vars hpure hlam fun c x w t hb hct hf hl hty => ?_
      refine hrec w ?_ _ (hD' c x t hb hct hf hty)
        (captured_typed_lookup hct x w t (by simp [mem_id]) hl hty)
      have := lookup_size hl
      simp only [Value.ClosureV.sizeOf_spec, Env.Env.sizeOf_spec]; omega
    | _ => simp [value_checks] at hc
  | _ =>
    simp only [value_checks] at hc
    first
    | exact .base _ v (prim_base hc)
    | exact .base _ v hc

end

end Inox.Encoded
