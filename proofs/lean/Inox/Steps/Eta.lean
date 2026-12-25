/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Lowered.Eval
public import Inox.Simplified
import all Inox.FEval
import all Inox.Semantics

@[expose] public section


/-!
# `eta` at any type arguments

The construction `C(e.f1, …, e.fn)` of the fields of `e`, in their order, is `e` wherever `e` is a
construction of `C` at the same type arguments. `Simplified.etaCheck` takes this step for a variable
whose type has no type arguments. Here, `e` is any expression, and the check tells from the code
that each of its values is such a construction (`builtE`): from the constructions in its branches,
from the lets, the types and the kinds of its variables, and from the bodies of the functions that
it calls. The step keeps the value (`etaE_refines`), also of a sort with an invariant, which the
value satisfies, and it keeps the failures where the sort has none (`etaE_equiv`).
-/

namespace Inox.Steps.Eta

open Inox.Semantics Inox.Simplified Inox.Lowered

/-- The type without the refinements around it. -/
def unrefined : Ty → Ty
  | .RefinementType _ T _ => unrefined T
  | T => T

/-- Whether the values of the type `T` are constructions of `c` with `m` fields, of type arguments
whose erasures are those of `tps`: the type is of the sort of `c`, which has no other
constructor. -/
def builtTy (cs : List Constructor) (c : Id) (tps : List Ty) (m : Nat) (T : Ty) : Bool :=
  match unrefined T with
  | .ADTType s tps' =>
    tysBeq (erase_all tps') (erase_all tps) && cs.all fun
      | .Constructor d s' fs => s' != s || (d == c && fs.length == m)
  | _ => false

/-- Whether the values of the kind `k` are constructions of `c` with `m` fields, of type arguments
whose erasures are those of `tps`. -/
def builtK (cs : List Constructor) (K : KindTab) (c : Id) (tps : List Ty) (m : Nat) : LK → Bool
  | .data s =>
    tysBeq (K.targs s) (erase_all tps) && cs.all fun
      | .Constructor d _ _ =>
        match K.kinds d (K.targs s) with
        | some (s', ks) => s' != s || (d == c && ks.length == m)
        | none => true
  | _ => false

/-- Whether each value of `e` is a construction of `c` with `m` fields at the type arguments `tps`,
where the facts `Fs` hold, as told from the code: from the bodies of the functions `fns` also,
where the calls of those of `B` are such constructions, `n` deep. -/
def builtE (fns : List FunDef) (cs : List Constructor) (c : Id) (tps : List Ty) (m : Nat) :
    Nat → List Id → List Fact → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, B, Fs, e =>
    match e with
    | .ADT d tps' es => d == c && tysBeq tps' tps && es.length == m
    | .IfExpr _ a b => builtE fns cs c tps m n B Fs a && builtE fns cs c tps m n B Fs b
    | .Let x v b => builtE fns cs c tps m n B (letFacts Fs x v) b
    | .Assume _ b | .PropAssume _ b => builtE fns cs c tps m n B Fs b
    | .Variable x => Fs.any fun
      | .binds y v => y == x && builtE fns cs c tps m n B Fs v
      | .typed y T => y == x && closedTys tps && builtTy cs c tps m T
      | .kinded K y k => y == x && closedTys tps && builtK cs K c tps m k
      | _ => false
    | .FunctionInvocation f _ _ => closedTys tps && (B.contains f ||
      match lookup_fun fns f with
      | .Ok (.FunDef _ _ _ _ _ body) => builtE fns cs c tps m n (f :: B) [] body
      | _ => false)
    | _ => false

/-- The value `v` is a construction of `c` with `m` fields at the type arguments `tps`. -/
def Built (O : Oracle) (tenv : List TypeBinding) (c : Id) (tps : List Ty) (m : Nat) (v : Value) :
    Prop :=
  ∃ vs, v = .ADTV c (erase_all (O.resolve_all tenv tps)) vs ∧ vs.length = m

section
variable {As : Asm} {O : Oracle} {P : Program} {cs : List Constructor} {c : Id} {tps : List Ty}
  {m : Nat}

theorem ofTys_len {ss : List ADTSort} : ∀ {fs : List Param} {vs : List Value}, OfTys cs ss fs vs →
    vs.length = fs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [ofTys_len h]

theorem substParams_len (σ : List (Id × Ty)) : ∀ fs, (substParams σ fs).length = fs.length
  | [] => rfl
  | .Param _ _ :: fs => by simp [substParams, substParams_len σ fs]

theorem ofTy_unrefined {ss : List ADTSort} : ∀ {T : Ty} {v : Value}, OfTy cs ss T v →
    OfTy cs ss (unrefined T) v
  | _, _, .refine h => by rw [unrefined]; exact ofTy_unrefined h
  | _, _, h@(.int _) | _, _, h@(.bool _) | _, _, h@(.real _) | _, _, h@(.bv _)
  | _, _, h@(.char _) | _, _, h@.unit | _, _, h@(.str _) | _, _, h@(.fp _ _ _) | _, _, h@(.rm _)
  | _, _, h@(.tuple ..) | _, _, h@(.adt ..) | _, _, h@(.tparam ..) | _, _, h@.fn | _, _, h@.pi | _, _, h@.prop => h
  | .SetType _, _, h | .BagType _, _, h | .MapType _ _, _, h | .SigmaType _ _, _, h => h

theorem builtTy_ok {tenv : List TypeBinding} (hO : O.Sound) {ss : List ADTSort} {T : Ty}
    (hc : closedTys tps = true) (h : builtTy cs c tps m T = true) {v : Value}
    (hv : OfTy cs ss T v) : Built O tenv c tps m v := by
  unfold builtTy at h
  have hv := ofTy_unrefined hv
  split at h
  · next s tps' hT =>
    rw [hT] at hv
    simp only [Bool.and_eq_true] at h
    cases hv with
    | @adt d _ _ fs vs _ _ _ hl hs hln hvs vtps he =>
      have hm := List.all_eq_true.mp h.2 _ (lookup_ctor_mem hl).1
      simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, hm⟩ := hm
      refine ⟨vs, ?_, by rw [ofTys_len hvs, substParams_len]; exact hm⟩
      rw [resolve_all_closed hO tenv hc, ← he, tysBeq_eq _ _ h.1]
  · cases h

theorem has_tuple_len {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals} :
    ∀ {ks : List LK} {vs : List Value}, Has T Cd (.tuple ks) (.TupleV vs) → vs.length = ks.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by cases h with | tupleCons _ hr => simp [has_tuple_len hr]

theorem builtK_ok {tenv : List TypeBinding} (hO : O.Sound) {K : KindTab} {Cd : Vals} {k : LK}
    (hK : ∀ c s tps ks, K.kinds c tps = some (s, ks) → K.targs s = tps ∧
      ∃ s' fs, lookup_ctor cs c = .Ok (.Constructor c s' fs))
    (hc : closedTys tps = true) (h : builtK cs K c tps m k = true) {v : Value}
    (hv : Has K.kinds Cd k v) : Built O tenv c tps m v := by
  unfold builtK at h
  split at h
  · next s =>
    simp only [Bool.and_eq_true] at h
    cases hv with
    | @data _ d tps' ks vs hk hvs hd =>
      obtain ⟨ht, s', fs, hl⟩ := hK _ _ _ _ hk
      have hm := List.all_eq_true.mp h.2 _ (lookup_ctor_mem hl).1
      simp only [ht, hk, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
      obtain ⟨rfl, hm⟩ := hm
      refine ⟨vs, ?_, by rw [has_tuple_len hvs]; exact hm⟩
      rw [resolve_all_closed hO tenv hc, ← tysBeq_eq _ _ h.1, ht]
  · cases h

theorem list_len {fuel : Int} {env : Env} : ∀ {es : List Expr} {vs : List Value},
    feval_listA As noGraph O P fuel env es = .Ok vs → vs.length = es.length
  | [], _, h => by rw [feval_listA] at h; cases h; rfl
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · split at h
      · next hr => cases h; simp [list_len hr]
      · cases h
      · cases h
    · cases h
    · cases h

theorem builtE_ok (hO : O.Sound) (hA : Inox.FLocal.ALocal As) {fns : List FunDef} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) :
    ∀ (n : Nat) (B : List Id) (Fs : List Fact) (e : Expr), builtE fns cs c tps m n B Fs e = true →
      ∀ (fuel : Int), (∀ f ∈ B, ∀ j, j ≤ fuel → ∀ θ tenv vs v,
        fcallA As noGraph O P j f θ tenv vs = .Ok v → ∀ tenv, Built O tenv c tps m v) →
      ∀ (env : Env) (v : Value), (∀ f ∈ Fs, f.Holds (A := As) O P fuel env) →
        fevalA As noGraph O P fuel env e = .Ok v → Built O (env_types env) c tps m v
  | 0, _, _, _, h => by simp [builtE] at h
  | n + 1, B, Fs, e, h => by
    have ih := builtE_ok hO hA hP n
    intro fuel hB env v hF hv
    unfold builtE at h
    split at h
    · next d tps' es =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨rfl, ht⟩, hl⟩ := h
      cases tysBeq_eq _ _ ht
      rw [fevalA] at hv
      split at hv
      · next vs hvs => exact ⟨vs, fconstruct_ok hv, (list_len hvs).trans hl⟩
      · cases hv
      · cases hv
    · simp only [Bool.and_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · split at hv
        · exact ih _ _ _ h.1 fuel hB env v hF hv
        · exact ih _ _ _ h.2 fuel hB env v hF hv
      · cases hv
      · cases hv
    · next x a b =>
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        have := ih _ _ _ h fuel hB _ v (letFacts_hold hA hw hF) hv
        cases env; exact this
      · cases hv
      · cases hv
    · rw [fevalA] at hv
      split at hv
      · split at hv
        · exact ih _ _ _ h fuel hB env v hF hv
        · cases hv
      · cases hv
      · cases hv
    · exact ih _ _ _ h fuel hB env v hF (Inox.FMono.feval_propAssume_body hv)
    · next x =>
      rw [fevalA] at hv
      obtain ⟨f, hf, hq⟩ := List.any_eq_true.mp h
      clear h
      have hf := hF f hf
      cases f <;> simp only [Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
      case binds y a =>
        obtain ⟨rfl, hq⟩ := hq
        obtain ⟨w, hw, ha⟩ := hf
        rw [hv] at hw
        cases hw
        exact ih _ _ _ hq fuel hB env v hF ha
      case typed y T =>
        obtain ⟨⟨rfl, hc⟩, hq⟩ := hq
        obtain ⟨w, hw, ha⟩ := hf
        rw [hv] at hw
        cases hw
        subst hP
        exact builtTy_ok hO hc hq ha
      case kinded K y k =>
        obtain ⟨⟨rfl, hc⟩, hq⟩ := hq
        obtain ⟨w, hw, ⟨Cd, ha⟩, hK⟩ := hf
        rw [hv] at hw
        cases hw
        subst hP
        exact builtK_ok hO hK hc hq ha
    · next f θ es =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      obtain ⟨hc, h⟩ := h
      rw [fevalA] at hv
      split at hv
      · rcases h with h | h
        · exact hB f (List.contains_iff_mem.mp h) fuel (Int.le_refl _) _ _ _ _ hv _
        · split at h
          · next g tparams params pts rt body hl =>
            -- the calls of the function, by induction on the fuel
            have key : ∀ (k : Nat) (j : Int), j.toNat ≤ k → j ≤ fuel → ∀ θ tenv vs v,
                fcallA As noGraph O P j f θ tenv vs = .Ok v → ∀ tenv, Built O tenv c tps m v := by
              have indep : ∀ {t t' v}, Built O t c tps m v → Built O t' c tps m v := fun {t t' v} h => by
                unfold Built at h ⊢
                rw [resolve_all_closed hO _ hc] at h ⊢
                exact h
              intro k
              induction k with
              | zero =>
                intro j hj _ θ tenv vs v h
                subst hP
                rw [fcallA] at h
                split at h
                · cases h
                · omega
              | succ k ihk =>
                intro j hj hjf θ tenv vs v hcl tenv'
                subst hP
                rw [fcallA] at hcl
                split at hcl
                · cases hcl
                · next hpos =>
                  simp only [hl] at hcl
                  split at hcl
                  · refine indep (ih _ _ _ h (j - 1) (fun g hg i hi => ?_) _ v (fun _ h => by cases h) hcl)
                    rcases List.mem_cons.mp hg with rfl | hg
                    · exact ihk i (by omega) (by omega)
                    · exact hB g hg i (by omega)
                  · cases hcl
                  · cases hcl
            exact key fuel.toNat fuel (Nat.le_refl _) (Int.le_refl _) _ _ _ _ hv _
          · cases h
      · cases hv
      · cases hv
    · cases h

/-- Whether `e` selects the field `p` of `a`. -/
def isSelOf (a : Expr) (p : Param) (e : Expr) : Bool :=
  match e with
  | .ADTSelector a' f => f == fieldName p && exprEq 1000 a' a
  | _ => false

/-- Whether the sort `s` has no invariant. -/
def noInvAt (ss : List ADTSort) (s : Id) : Bool :=
  match lookup_sort ss s with
  | .Ok (.Sort _ _ none _) => true
  | _ => false

/-- `eta`: the construction of the fields of `t'`, in their order, is `t'`, where each value of `t'`
is a construction of the same constructor at the same type arguments. If `part`, the sort has no
invariant. -/
def etaE (fns : List FunDef) (cs : List Constructor) (ss : List ADTSort) (part : Bool)
    (Fs : List Fact) (t t' : Expr) : Bool :=
  match t with
  | .ADT c tps es =>
    match lookup_ctor cs c with
    | .Ok (.Constructor _ s fs) =>
      (!part || noInvAt ss s) && !fs.isEmpty && decide (fs.map fieldName).Nodup &&
        es.length == fs.length && (es.zip fs).all (fun (e, p) => isSelOf t' p e) &&
        builtE fns cs c tps fs.length 100 [] Fs t'
    | _ => false
  | _ => false

/-- The fields of a construction, selected in their order, are its arguments. -/
theorem sels_list {fuel : Int} {env : Env} {a : Expr} {all : List Param} {vs0 : List Value}
    {ts : List Ty} {s : Id} (hP : ctorsOf P = cs) (hl : lookup_ctor cs c = .Ok (.Constructor c s all))
    (ha : fevalA As noGraph O P fuel env a = .Ok (.ADTV c ts vs0)) :
    ∀ (es : List Expr) (fs : List Param) (vs : List Value), es.length = fs.length →
      vs.length = fs.length → ((es.zip fs).all fun (e, p) => isSelOf a p e) = true →
      (fs.map fieldName).Nodup →
      (∀ x, x ∈ fs.map fieldName → select_field all vs0 x = select_field fs vs x) →
      feval_listA As noGraph O P fuel env es = .Ok vs
  | [], [], [], _, _, _, _, _ => by rw [feval_listA]
  | [], [], _ :: _, _, h, _, _, _ => by simp at h
  | [], _ :: _, _, h, _, _, _, _ | _ :: _, [], _, h, _, _, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _, _, _ => by simp at h
  | e :: es, p :: fs, v :: vs, h1, h2, h3, h4, h5 => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h3
    simp only [List.map_cons, List.nodup_cons] at h4
    have ht := sels_list hP hl ha es fs vs (by simpa using h1) (by simpa using h2) h3.2 h4.2
      fun x hx => by
        rw [h5 x (List.mem_cons_of_mem _ hx)]
        obtain ⟨f, T⟩ := p
        rw [select_field, dite_eq_right]
        rintro rfl; exact h4.1 hx
    have he : fevalA As noGraph O P fuel env e = .Ok v := by
      have hs := h3.1
      unfold isSelOf at hs
      split at hs
      · next a' f =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨rfl, hs⟩ := hs
        rw [exprEq_eq _ _ _ hs, fevalA, ha]
        obtain ⟨f, T⟩ := p
        have : select_field all vs0 f = .Ok v :=
          (h5 f List.mem_cons_self).trans (by simp [select_field])
        cases P
        simp only [ctorsOf] at hP
        subst hP
        simp only [fieldName]
        simp only [hl, this]
      · cases hs
    rw [feval_listA, he]
    simp only [ht]

theorem etaE_both (hO : O.Sound) (hA : Inox.FLocal.ALocal As) {fns : List FunDef} {ss : List ADTSort}
    {is : List Interpretation} {eqm : FunctionEquality} {ft : FunctionTypes}
    (hP : P = .Program fns cs ss is eqm ft) {part : Bool} {Fs : List Fact} {t t' : Expr}
    (h : etaE fns cs ss part Fs t t' = true) :
    Refines (A := As) O P Fs t t' ∧ (part = true → Equiv (A := As) O P Fs t t') := by
  unfold etaE at h
  split at h
  swap
  · cases h
  next c tps es =>
  split at h
  swap
  · cases h
  next c0 s fs hl =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hi, hne⟩, hnd⟩, hln⟩, hs⟩, hb⟩ := h
  obtain ⟨-, s1, fs1, hc0⟩ := lookup_ctor_mem hl
  cases hc0
  -- where `t'` has a value, the arguments have those of its fields
  have key : ∀ fuel env w, (∀ f ∈ Fs, f.Holds (A := As) O P fuel env) →
      fevalA As noGraph O P fuel env t' = .Ok w → ∃ vs,
        w = .ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs ∧
          feval_listA As noGraph O P fuel env es = .Ok vs := by
    intro fuel env w hF hw
    obtain ⟨vs, rfl, hvl⟩ := builtE_ok hO hA hP _ _ _ _ hb fuel (fun _ h => by cases h) env w hF hw
    exact ⟨vs, rfl, sels_list (by rw [hP]; rfl) hl hw es fs vs hln hvl hs hnd fun _ _ => rfl⟩
  -- the first argument has a value only where `t'` does
  obtain ⟨e0, es', he⟩ : ∃ e0 es', es = .ADTSelector t' e0 :: es' := by
    cases fs with
    | nil => simp at hne
    | cons p fs =>
      cases es with
      | nil => simp at hln
      | cons e es =>
        simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hs
        have hs := hs.1
        unfold isSelOf at hs
        split at hs
        · next a' f _ =>
          simp only [Bool.and_eq_true] at hs
          exact ⟨f, es, by rw [exprEq_eq _ _ _ hs.2]⟩
        · cases hs
  refine ⟨fun fuel env v hF hv => ?_, fun hp fuel env hF => ?_⟩
  · rw [fevalA] at hv
    cases hw : fevalA As noGraph O P fuel env t' with
    | Ok w =>
      obtain ⟨vs, rfl, hvs⟩ := key fuel env w hF hw
      simp only [hvs] at hv
      rw [fconstruct_ok hv]
    | Stuck => rw [he, feval_listA, fevalA, hw] at hv; cases hv
    | OutOfFuel => rw [he, feval_listA, fevalA, hw] at hv; cases hv
  · cases hw : fevalA As noGraph O P fuel env t' with
    | Ok w =>
      obtain ⟨vs, rfl, hvs⟩ := key fuel env w hF hw
      rw [fevalA]
      simp only [hvs]
      have hi := hi.resolve_left (by simp [hp])
      unfold noInvAt at hi
      subst hP
      rw [fconstructA]
      simp only [hl]
      split at hi
      · next hsrt => simp only [hsrt]
      · cases hi
    | Stuck => rw [fevalA, he, feval_listA, fevalA, hw]
    | OutOfFuel => rw [fevalA, he, feval_listA, fevalA, hw]

end

end Inox.Steps.Eta
