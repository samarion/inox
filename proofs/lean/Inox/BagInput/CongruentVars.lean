/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.ReadForm
public import Inox.SameAlike
public import Inox.RefBack
public import Inox.Joined.Held
public import Inox.Joined.TcvEquiv
public import Inox.Joined.Admissible
public import Inox.Quotient.Ground
public import Inox.Quotient.Reflexive
public import Inox.Quotient.Congruent
public import Inox.ApplyTyping
public import Inox.Truth
public import Inox.SameFo
public import Inox.FnApply
public import Inox.MonoAll
public import Inox.CheckEquiv
public import Inox.ExprEq
public import Inox.Quotient.Bound
import all Inox.Semantics

@[expose] public section

/-!
# The function values of a solution are congruent

Inox types a closure at a type of functions only where it is congruent (`Question.congruent`): on
arguments of the types of its parameters that are the same at every depth (`same_upto`), it has results
that are the same at every depth. The values of a type of functions that a solution gives its variables
are therefore congruent as `CongruentAt` asks (`congruentAt_of_typed`), where

- the closure is admitted at one type only, up to erasure (`admitted_erase_eq`), so that the types that
  `CongruentAt` quantifies over are its declared one;
- its arguments and its result are of types whose values `same_upto` compares by the equality of the
  semantics, whatever the depth: integers, Booleans, the unit, characters, bit-vectors, rounding modes
  and quotients (`flatArgB`), and whose values of the shape of the type are of the type: for
  quotients, where the representations of `LinkRep` make values of the type in the empty
  environment (`RepsClosed`).

The values of the other variables, of types of data that the program compares, hold no function value
(`noFn_not_holds`). `congruentValues_of_solution` derives `InputRead.CongruentValues` of the values of a
solution whose variables are of these types (`congruentTysB`).
-/

namespace Inox.BagInput
open Inox.Semantics Inox.Quotient

variable {O : Oracle}

/-! ## The type of a closure -/

/-- A value admitted at two types is admitted at types of the same erasure. -/
theorem admitted_erase_eq (hO : O.SoundRest) {P : Program} {T T' : Ty} {f : Value}
    (h : admitted O P T f = true) (h' : admitted O P T' f = true) : erase T = erase T' := by
  obtain ⟨_, _, h1⟩ := Inox.Joined.tcv_of_admissible hO (admissible_of_admitted h)
  obtain ⟨_, _, h2⟩ := Inox.Joined.tcv_of_admissible hO (admissible_of_admitted h')
  simpa only [erase_erase] using Inox.Joined.tcv_type_ev hO h1 h2 (Inox.Equivalent.eqv_refl f)

/-! ## Flat types -/

/-- The sort has an equality: its values are values of a quotient. -/
def quotSortB (P : Program) (s : Id) : Bool :=
  match lookup_sort (sorts P) s with
  | .Ok (.Sort _ _ _ (some _)) => true
  | _ => false

theorem quotSort_eq {P : Program} {c s : Id} (hc : ctorSort P c = some s) (hq : quotSortB P s = true) :
    ∃ f, sort_equality P c = some f := by
  obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
  simp only [ctorSort] at hc
  simp only [quotSortB, sorts] at hq
  simp only [sort_equality]
  split at hc
  · next k s' fs' hk =>
    cases hc
    rw [hk]
    split at hq
    · next n ys inv f hl => exact ⟨f, by simp only [hl]⟩
    · cases hq
  · cases hc

/-- The types of the arguments and results of the function values that are known to be congruent: types whose
values `same_upto` compares by the equality of the semantics at every depth, and whose values of the shape
of the type are of the type. -/
def flatArgB (P : Program) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .BVType _ _ | .RoundingModeType => true
  | .ADTType s tps => quotSortB P s && cmpT (cmpSorts P) false (.ADTType s tps)
  | _ => false

theorem flat_cmpT {P : Program} {t : Ty} (h : flatArgB P t = true) : cmpT (cmpSorts P) false t = true := by
  cases t <;> simp only [flatArgB, Bool.false_eq_true, Bool.and_eq_true] at h <;> first
    | rfl | exact h.2

theorem flat_cmpA {P : Program} : ∀ {ts : List Ty}, (∀ t ∈ ts, flatArgB P t = true) →
    cmpA (cmpSorts P) false ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [cmpA, Bool.and_eq_true]
    exact ⟨flat_cmpT (h t List.mem_cons_self), flat_cmpA fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

/-- The representations of `LinkRep` make values of the quotients of the program in the empty
environment. -/
def RepsClosed (O : Oracle) (P : Program) : Prop :=
  ∀ c s f tps x, ctorSort P c = some s → sort_equality P c = some f →
    Inox.Joined.LinkRep (cmpSorts P) O P f tps x →
      O.has_type P (.Env [] []) (.ADTV c tps [x]) (.ADTType s tps) = true

/-- The values of the shape of a flat type are of the type. -/
theorem flat_typed (hO : O.Sound) {P : Program} (hRC : RepsClosed O P) {t : Ty} (ht : flatArgB P t = true)
    {a : Value}
    (h : HasS O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT t) a) :
    O.has_type P (.Env [] []) a t = true := by
  cases t <;> simp only [flatArgB, Bool.false_eq_true, Bool.and_eq_true] at ht
  case ADTType s tps =>
    simp only [shapeT] at h
    cases h with
    | adt hs he _ _ _ =>
      obtain ⟨f, hf⟩ := quotSort_eq hs ht.1
      rw [hf] at he; cases he
    | quot hs he hr => exact hRC _ _ _ _ _ hs he hr
  all_goals
    simp only [shapeT] at h
    cases h with
    | base hk hr =>
      rw [hO.has_type _ _ _ _ (by wf_leaf)]
      cases a <;> simp_all [baseKind, inRange, prim_has_type]

/-- A typed value of a flat type is of its shape, and its bags have positive multiplicities. -/
theorem flat_good {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound) {P : Program}
    (hC : SortsCmp (cmpSorts P) P) {t : Ty} (ht : flatArgB P t = true) (he : erase t = t)
    {vars : List Binding} {r : Value} (h : O.has_type P (.Env [] vars) r t = true) :
    Inox.Quotient.Good O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT t) r := by
  have hE := hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h
  rw [show env_types (.Env [] vars) = [] from rfl, Inox.QEquiv.resolveT_nil, he] at hE
  refine ⟨?_, pos_of_hasE hC hE (flat_cmpT ht)⟩
  cases t <;> simp only [flatArgB, Bool.false_eq_true, Bool.and_eq_true] at ht
  case ADTType s tps =>
    cases hE with
    | @adt _ c _ ts vs hs hf hl _ hty =>
      obtain ⟨f, hq⟩ := quotSort_eq hs ht.1
      have h1 := hl.trans (hC.one _ _ _ _ hq hf)
      match vs, h1, hty with
      | [x], _, ⟨env, args, hty⟩ =>
        have h2 := ht.2
        simp only [cmpT, Bool.and_eq_true] at h2
        exact .quot hs hq ⟨h2.2, c, env, s, args, hq, hty⟩
    | prim h => simp [prim_has_type] at h
  all_goals
    cases hE with
    | prim h =>
      simp only [prim_has_type] at h
      split at h <;> first
        | exact .base rfl rfl
        | exact .base rfl h
        | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
           obtain ⟨⟨rfl, rfl⟩, h1, h2⟩ := h
           exact .base rfl (by simp [inRange, h1, h2]))
        | cases h

open Classical in
/-- `same_upto` compares a value of the shape of a flat type to any value by the equality of the
semantics, at every positive depth. -/
theorem flat_same_pos {P : Program} {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop}
    {t : Ty} (ht : flatArgB P t = true) {a : Value} (ha : HasS O P F Rep (shapeT t) a)
    (qa : Question → Bool) (b : Value) {n : Int} (hn : 0 < n) :
    same_upto_with O qa P n a b = decide (∃ fuel, O.value_eq P fuel a b = .Ok true) := by
  cases t <;> simp only [flatArgB, Bool.false_eq_true, Bool.and_eq_true] at ht
  case ADTType s tps =>
    simp only [shapeT] at ha
    cases ha with
    | adt hs he _ _ _ =>
      obtain ⟨f, hf⟩ := quotSort_eq hs ht.1
      rw [hf] at he; cases he
    | quot hs he _ => exact Inox.Encoded.same_upto_eq_adt hn he _ _ _
  all_goals
    simp only [shapeT] at ha
    cases ha with
    | base hk _ =>
      exact Inox.Encoded.same_upto_leaf hn (by cases a <;> simp_all [baseKind, Inox.Encoded.LeafV]) b

open Classical in
/-- Values of the shape of a flat type are the same at every depth where the semantics finds them
equal. -/
theorem flat_same_iff (hO : O.Sound) {P : Program} {F : Id → List Ty → Option (List Shape)}
    {Rep : Id → List Ty → Value → Prop} {t : Ty} (ht : flatArgB P t = true) {a : Value}
    (ha : HasS O P F Rep (shapeT t) a) (qa : Question → Bool) (b : Value) :
    (∀ n, same_upto_with O qa P n a b = true) ↔ Veq O P a b true := by
  rw [veq_iff hO]
  constructor
  · intro h
    have := flat_same_pos ht ha qa b (n := 1) (by omega)
    rw [h 1] at this
    exact of_decide_eq_true this.symm
  · intro h n
    by_cases hn : n ≤ 0
    · exact Inox.Encoded.same_upto_nonpos hn a b
    · rw [flat_same_pos ht ha qa b (by omega)]; exact decide_eq_true h

/-! ## Congruent closures -/

theorem forall₂_zip {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ p ∈ xs.zip ys, R p.1 p.2
  | [], [], _, _, h => by cases h
  | _ :: _, _ :: _, .cons h hs, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h
    · exact forall₂_zip hs p hp

/-- Arguments that are alike at the shapes of flat types are of these shapes, and the same at every
depth. -/
theorem alike_args (hO : O.Sound) {P : Program} {F : Id → List Ty → Option (List Shape)}
    {Rep : Id → List Ty → Value → Prop} (qa : Question → Bool) :
    ∀ {ts : List Ty} {vs vs' : List Value}, (∀ t ∈ ts, flatArgB P t = true) →
      vs.length = ts.length → vs'.length = ts.length →
      (∀ (i : Nat) T a b, (shapeA ts)[i]? = some T → vs[i]? = some a → vs'[i]? = some b →
        Alike O P F Rep T a b) →
      List.Forall₂ (fun a t => HasS O P F Rep (shapeT t) a) vs ts ∧
        List.Forall₂ (fun a t => HasS O P F Rep (shapeT t) a) vs' ts ∧
        ∀ n, all_same_upto_with O qa P n vs vs' = true
  | [], [], [], _, _, _, _ => ⟨.nil, .nil, fun n => by rw [all_same_upto_with.eq_def]⟩
  | [], _ :: _, _, _, hl, _, _ | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, _, hl, _ | _ :: _, _ :: _, [], _, _, hl, _ => by simp at hl
  | t :: ts, a :: vs, b :: vs', hf, hl, hl', h => by
    have h0 := h 0 (shapeT t) a b rfl rfl rfl
    obtain ⟨i1, i2, i3⟩ := alike_args hO qa (fun u hu => hf u (List.mem_cons_of_mem _ hu))
      (by simpa using hl) (by simpa using hl') (fun i T a b => h (i + 1) T a b)
    refine ⟨.cons h0.1.1 i1, .cons h0.2.1.1 i2, fun n => ?_⟩
    rw [all_same_upto_with.eq_def]
    simp only [Bool.and_eq_true]
    exact ⟨(flat_same_iff hO (hf t List.mem_cons_self) h0.1.1 qa b).2 h0.2.2 n, i3 n⟩

open Classical in
/-- A closure typed at a type of functions between flat types is congruent at every type that it is
admitted at, which is of the erasure of that type. -/
theorem congruentAt_of_typed (hO : O.Sound) (hR : O.Respects) {P : Program} (hTW : O.TypingWF P)
    (hC : SortsCmp (cmpSorts P) P) (hRC : RepsClosed O P) {ts : List Ty} {u : Ty}
    (hts : ∀ t ∈ ts, flatArgB P t = true) (hu : flatArgB P u = true)
    (he : erase (.FunctionType ts u) = .FunctionType ts u) {f : Value}
    (hf : O.has_type P (.Env [] []) f (.FunctionType ts u) = true) :
    CongruentAt (cmpSorts P) O P (Inox.Joined.LinkRep (cmpSorts P) O P) f := by
  have hA := hTW.toAnswered
  simp only [erase, Ty.FunctionType.injEq] at he
  obtain ⟨hets, heu⟩ := he
  intro T ts0 u0 hT hadm
  have e := admitted_erase_eq hO.toSoundRest hadm (Inox.Encoded.typed_admitted_fn hO hA (t := .FunctionType ts u) trivial hf)
  rw [hT] at e
  simp only [erase, hets, heu, Ty.FunctionType.injEq] at e
  obtain ⟨e1, e2⟩ := e
  subst ts0 u0
  refine ⟨flat_cmpA hts, flat_cmpT hu, ?_⟩
  obtain ⟨ps, b, tys, vars, rfl⟩ : ∃ ps b tys vars, f = .ClosureV ps b (.Env tys vars) := by
    have h := hf
    rw [(hA.so hO).has_type _ _ _ _ (hA.wf (q := .has_type ..) h)] at h
    cases f <;> simp at h
    next ps b e => cases e; exact ⟨_, _, _, _, rfl⟩
  obtain ⟨pg, fht, cg, -⟩ := Inox.Encoded.typed_closure hO hA hf
  rw [hets] at pg
  intro vs vs' hl hl' hal n v hap
  obtain ⟨g1, g2, sm⟩ := alike_args hO O.answer hts (hl.trans (shapeA_length ts))
    (hl'.trans (shapeA_length ts)) hal
  have ty : ∀ {ws : List Value}, List.Forall₂ (fun a t =>
      HasS O P (fieldShapes P) (Inox.Joined.LinkRep (cmpSorts P) O P) (shapeT t) a) ws ts →
      O.have_types P (.Env [] []) ws ts = true := fun h =>
    hA.detC _ _ (det_types hTW h.length_eq fun p m => hA.det hO
      (flat_typed hO hRC (hts _ (List.of_mem_zip m).2) (forall₂_zip h p m)))
  have hap' := Inox.Truth.fapply_sound_guarded_with hO hA hA.consistentC hap
  have cS := (hA.det hO (q := .congruent P (.ClosureV ps b (.Env tys vars))) cg).rhs hA.consistentC
  simp only [Oracle.rhsWith] at cS
  rw [decide_eq_true_iff] at cS
  simp only [env_types, pg] at cS
  have c1 := cS vs vs'
  have t1 : O.answer (.have_types P (.Env [] []) vs ts) = true := ty g1
  have t2 : O.answer (.have_types P (.Env [] []) vs' ts) = true := ty g2
  simp only [sm, t1, t2, implies_true, decide_true, Bool.and_true, Bool.not_true, Bool.false_or,
    Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at c1
  rcases c1 with c1 | ⟨fuel, x, y, ⟨h1, h2⟩, h3⟩
  · have := c1 n v
    simp [hap'] at this
  · cases Inox.BridgeWith.apply_ok_unique hO hap' h1
    rw [apply_with_answer'] at h2
    refine ⟨fuel, y, Inox.Joined.fapply_of_apply hO (Inox.Joined.decides hO hR hA P) h2, ?_⟩
    rw [← apply_with_answer'] at h2
    have r1 := flat_good hTW hO hC hu heu ((Inox.Joined.fht_with hO hA fht hA.consistentC hap').2 (ty g1))
    have r2 := flat_good hTW hO hC hu heu ((Inox.Joined.fht_with hO hA fht hA.consistentC h2).2 (ty g2))
    exact ⟨r1, r2, (flat_same_iff hO hu r1.1 O.answer y).1 h3⟩

/-! ## The values of the variables -/

/-- A value that holds no function holds no function value. -/
theorem noFn_not_holds {v f : Value} (h : Holds v f) : NoFn v → False := by
  induction h with
  | fn => intro h; cases h with | scalar h => simp [Equivalent.scalar] at h
  | tuple hm _ ih =>
    intro h
    cases h with
    | scalar h => simp [Equivalent.scalar] at h
    | tup h => exact ih (h _ hm)
  | adt hm _ ih =>
    intro h
    cases h with
    | scalar h => simp [Equivalent.scalar] at h
    | adt h => exact ih (h _ hm)
  | entry hm _ ih =>
    intro h
    cases h with
    | scalar h => simp [Equivalent.scalar] at h
    | map _ h _ => exact ih (h _ _ hm)
  | default _ ih =>
    intro h
    cases h with
    | scalar h => simp [Equivalent.scalar] at h
    | map _ _ h => exact ih h

/-- The types of the variables whose values are known to be congruent: types of functions without
refinements between flat types, and types of data that the program compares, whose values hold no
function. -/
def congruentTyB (P : Program) (T : Ty) : Bool :=
  match T with
  | .FunctionType ts u => tyBeq (erase T) T && ts.all (flatArgB P) && flatArgB P u
  | _ => cmpT (cmpSorts P) true (erase T)

/-- `congruentTyB` of each type, in a program whose sorts are compared as `cmpSorts` says. -/
def congruentTysB (P : Program) (Ts : List Ty) : Bool :=
  Inox.Joined.cmpSortsB P && Ts.all (congruentTyB P)

/-- `congruentTysB` depends only on the constructors and the sorts of the program. -/
theorem congruentTysB_congr {P P' : Program} (hc : ctors P = ctors P') (hs : sorts P = sorts P')
    (Ts : List Ty) : congruentTysB P Ts = congruentTysB P' Ts := by
  have he : sort_equality P = sort_equality P' := by
    obtain ⟨_, _, _, _, _, _⟩ := P; obtain ⟨_, _, _, _, _, _⟩ := P'
    simp only [ctors, sorts] at hc hs; subst hc hs; rfl
  have hq : quotSortB P = quotSortB P' := by
    funext s; simp only [quotSortB, hs]
  have hf : flatArgB P = flatArgB P' := by
    funext t; cases t <;> simp only [flatArgB, hq, cmpSorts_congr hc hs]
  have hk : congruentTyB P = congruentTyB P' := by
    funext t; cases t <;> simp only [congruentTyB, hf, cmpSorts_congr hc hs]
  have hd : cmpDecls P = cmpDecls P' := by
    have h1 : allCtors P = allCtors P' := by
      obtain ⟨_, _, _, _, _, _⟩ := P; obtain ⟨_, _, _, _, _, _⟩ := P'
      simp only [ctors, sorts] at hc hs; subst hc hs; rfl
    have h : ∀ E b n S, cmpRound P E b n S = cmpRound P' E b n S := by
      intro E b n
      induction n with
      | zero => intro S; rfl
      | succ n ih => intro S; simp only [cmpRound, h1, he, hc, ih]
    simp only [cmpDecls, sortNames, hs, h]
  have hb : Inox.Joined.cmpSortsB P = Inox.Joined.cmpSortsB P' := by
    simp only [Inox.Joined.cmpSortsB, hd, Decls.ctorOk, hc, he]
  simp only [congruentTysB, hk, hb]

theorem congruentTyB_cases {P : Program} {T : Ty} (h : congruentTyB P T = true) :
    (∃ ts u, T = .FunctionType ts u ∧ erase T = T ∧ (∀ t ∈ ts, flatArgB P t = true) ∧
      flatArgB P u = true) ∨ cmpT (cmpSorts P) true (erase T) = true := by
  cases T
  case FunctionType ts u =>
    simp only [congruentTyB, Bool.and_eq_true, List.all_eq_true] at h
    exact .inl ⟨ts, u, rfl, tyBeq_eq _ _ h.1.1, h.1.2, h.2⟩
  all_goals exact .inr h

theorem forall₂_mem_left {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β},
    List.Forall₂ R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | [], [], _, _, h => by cases h
  | _ :: _, y :: _, .cons h hs, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, List.mem_cons_self, h⟩
    · obtain ⟨y', hy, h'⟩ := forall₂_mem_left hs x hx
      exact ⟨y', List.mem_cons_of_mem _ hy, h'⟩

/-- The function values that a value of a type of `congruentTyB` holds are congruent. -/
theorem congruent_of_typed (hO : O.Sound) (hR : O.Respects) {P : Program} (hTW : O.TypingWF P)
    (hC : SortsCmp (cmpSorts P) P) (hRC : RepsClosed O P) {T : Ty} (hT : congruentTyB P T = true)
    {vars : List Binding} {v : Value} (hv : O.has_type P (.Env [] vars) v T = true) :
    Within (CongruentAt (cmpSorts P) O P (Inox.Joined.LinkRep (cmpSorts P) O P)) v := by
  have hA := hTW.toAnswered
  intro g hg
  rcases congruentTyB_cases hT with ⟨ts, u, rfl, he, hts, hu⟩ | hc
  · have hv0 := (Inox.Encoded.has_type_vars hO hA he P vars [] v).symm.trans hv
    have e : g = v := by
      have h := hv0
      rw [(hA.so hO).has_type _ _ _ _ (hA.wf (q := .has_type ..) h)] at h
      cases hg <;> simp at h
      rfl
    subst e
    exact congruentAt_of_typed hO hR hTW hC hRC hts hu he hv0
  · have hE := hasE_of_type hTW hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) hv
    rw [show env_types (.Env [] vars) = [] from rfl, Inox.QEquiv.resolveT_nil] at hE
    exact (noFn_not_holds hg (noFn_hasE (W := dataSort (cmpSorts P))
      (fun s θ c k fs hs hk ts hf => dataSort_fields hC s θ c k fs hs hk ts hf) hE
      (detB_cmp (simple_erase T) hc))).elim

/-! ## Representations of a type of the empty environment -/

/-- Constructors of the same equality are the same constructor. -/
def eqCtorsB (P : Program) : Bool :=
  (ctors P).all fun k => (ctors P).all fun k' =>
    match sort_equality P (ctorId k), sort_equality P (ctorId k') with
    | some f, some f' => f != f' || ctorId k == ctorId k'
    | _, _ => true

theorem sort_equality_ctor {P : Program} {c f : Id} (h : sort_equality P c = some f) :
    ∃ k ∈ ctors P, ctorId k = c := by
  obtain ⟨fs, cs, ss, is, eqm, ft⟩ := P
  simp only [sort_equality] at h
  split at h
  · next k s fs' hk => exact ⟨_, (lookup_ctor_spec hk).1, (lookup_ctor_spec hk).2⟩
  · cases h

theorem eqCtors_eq {P : Program} (h : eqCtorsB P = true) {c c' f : Id} (hc : sort_equality P c = some f)
    (hc' : sort_equality P c' = some f) : c = c' := by
  obtain ⟨k, hk, rfl⟩ := sort_equality_ctor hc
  obtain ⟨k', hk', rfl⟩ := sort_equality_ctor hc'
  have := List.all_eq_true.1 (List.all_eq_true.1 h k hk) k' hk'
  simp only [hc, hc', bne_self_eq_false, Bool.false_or, beq_iff_eq] at this
  exact this

/-- The representations of `LinkRep` make values of the quotients in the empty environment, in a
program whose quotients are of data whose values are typed whatever is assumed, and whose equalities
are each that of one constructor. -/
theorem repsClosed_of (hO : O.Sound) {P : Program} (hTW : O.TypingWF P)
    (hP : DataProgram (cmpSorts P) O P) (hC : SortsCmp (cmpSorts P) P)
    (hI : InvDet O P (dataSort (cmpSorts P))) (hU : eqCtorsB P = true) : RepsClosed O P := by
  intro c s f tps x hs he hr
  obtain ⟨c', env, s', args, he', ht, e, hd⟩ := typedRep_det hTW hO hP.quot hr
  cases eqCtors_eq hU he' he
  have h1 := closed_type hTW hO (hP.sorts hC) hI ht (e ▸ hd)
  rw [e] at h1
  have h2 : O.has_type P (.Env [] []) (.ADTV c tps [x]) (.ADTType s' tps) = true := hTW.detC _ _ h1
  have hE := hasE_of_type hTW hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) h2
  rw [show env_types (.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil, erase] at hE
  generalize erase_all tps = t2 at hE
  cases hE with
  | adt hs' => rw [hs] at hs'; cases hs'; exact h2
  | prim h => simp [prim_has_type] at h

/-- **The values of a solution are congruent**, where the variables are of types of `congruentTysB` and the
representations of the quotients make values of their types (`RepsClosed`). -/
theorem congruentValues_of_solution (hO : O.Sound) (hR : O.Respects) {R : Inox.Joined.InputRead}
    (hTW : O.TypingWF R.program) (hck : congruentTysB R.program (R.vars.map fun p => R.tyOf p.1 p.2) = true)
    (hRC : RepsClosed O R.program) {vs : List Value} (hs : Inox.Joined.InputSolution O R vs) :
    Inox.Joined.InputRead.CongruentValues O R vs := by
  unfold Inox.Joined.InputRead.CongruentValues
  simp only [congruentTysB, Bool.and_eq_true, List.all_eq_true] at hck
  have hC := Inox.Joined.sortsCmp_cmpSorts hck.1
  intro _ v hv g hg _
  obtain ⟨T, hT, hvT⟩ := forall₂_mem_left hs.1 v hv
  have hty : O.has_type R.program (.Env [] (R.bindsOf vs)) v T = true := by
    rcases hvT with ⟨-, h, -⟩ | ⟨h, -⟩ <;> exact h
  exact congruent_of_typed hO hR hTW hC hRC (hck.2 T hT) hty g hg

end Inox.BagInput
