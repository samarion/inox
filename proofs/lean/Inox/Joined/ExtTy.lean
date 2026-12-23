/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.ClassParts
public import Inox.Joined.ExtCanon
public import Inox.Joined.SameTcv
public import Inox.Lowered.TypingOf
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section


/-!
# Extensional equality and classes, at types of functions of any order

Where the program compares functions by their values, two values of type-checked closures of a type
of `ExtT` are extensionally equal exactly when they are of one class at the type (`ext_iff_csame`).
These are the first-order types, tuples of types of `ExtT`, and the types of functions to such
types, curried ones included, whose parameters, which may be functions themselves, are of types
that the semantics gives exactly the values of type-checked closures (`ArgsTold`).

The class of a function is that of its results (`csame_iff_sameRes`), whatever its parameters are, at
the types of `ResultTy`. Having the same results is taken as the leaf relation of the typed relation
(`resLeaf`): applications keep it (`resLeaf_ok`), as functions with the same results give such results at
the arguments that a closure passes them, which are of type-checked closures.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

variable {O : Oracle} {P : Program}

/-! ## Classes at first-order types -/

/-- Equivalent values of a first-order type have the same normal form. -/
theorem ev_fo : ∀ (s : Nat) (T : Ty) (a b : Value), sizeOf a < s → FoTy P T →
    valTy (pCs P) (pSs P) T a = true → valTy (pCs P) (pSs P) T b = true →
    Inox.Equivalent.EV a b → canonD a = canonD b := by
  intro s
  induction s with
  | zero => intro T a b h; omega
  | succ s ih =>
    have hl : ∀ (Ts : List Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) →
        foTys (pSs P) (foSorts (pCs P) (pSs P)) Ts = true →
        valTys (pCs P) (pSs P) Ts xs = true → valTys (pCs P) (pSs P) Ts ys = true →
        Inox.Equivalent.EVs xs ys → canonDs xs = canonDs ys := by
      intro Ts
      induction Ts with
      | nil => intro xs ys _ _ h1 h2 _; cases xs <;> cases ys <;> simp_all [valTys]
      | cons U Us ihs =>
        intro xs ys hs hF h1 h2 he
        cases xs <;> cases ys <;> simp only [valTys, Bool.false_eq_true, Bool.and_eq_true] at h1 h2
        rename_i x xs y ys
        replace he : equiv_values _ _ = true := he
        unfold equiv_values at he
        obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp he
        simp only [foTys, Bool.and_eq_true] at hF
        simp only [canonDs]
        rw [ih U x y (hs x List.mem_cons_self) hF.1 h1.1 h2.1 e1,
          ihs xs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF.2 h1.2 h2.2 e2]
    have ha : ∀ (U : Ty) (xs ys : List Value), (∀ x ∈ xs, sizeOf x < s) → FoTy P U →
        valAll (pCs P) (pSs P) U xs = true → valAll (pCs P) (pSs P) U ys = true →
        Inox.Equivalent.EVs xs ys → canonDs xs = canonDs ys := by
      intro U xs
      induction xs with
      | nil =>
        intro ys _ _ _ _ he
        cases ys with
        | nil => rfl
        | cons y ys => replace he : equiv_values _ _ = true := he; simp at he
      | cons x xs ihs =>
        intro ys hs hF h1 h2 he
        cases ys with
        | nil => replace he : equiv_values _ _ = true := he; simp at he
        | cons y ys =>
          simp only [valAll, Bool.and_eq_true] at h1 h2
          replace he : equiv_values _ _ = true := he
          unfold equiv_values at he
          obtain ⟨e1, e2⟩ := Bool.and_eq_true_iff.mp he
          simp only [canonDs]
          rw [ih U x y (hs x List.mem_cons_self) hF h1.1 h2.1 e1,
            ihs ys (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hF h1.2 h2.2 e2]
    have hm : ∀ (K V : Ty) (xs ys : List MapEntry), sizeOf xs < s → FoTy P K → FoTy P V →
        valMap (pCs P) (pSs P) K V xs = true → valMap (pCs P) (pSs P) K V ys = true →
        Inox.Equivalent.EM xs ys → canonDE xs = canonDE ys := by
      intro K V xs
      induction xs with
      | nil =>
        intro ys _ _ _ _ _ he
        cases ys with
        | nil => rfl
        | cons y ys => replace he : equiv_map _ _ = true := he; simp at he
      | cons x xs ihs =>
        intro ys hs hK hV h1 h2 he
        obtain ⟨k, v⟩ := x
        cases ys with
        | nil => replace he : equiv_map _ _ = true := he; simp at he
        | cons y ys =>
          obtain ⟨k', v'⟩ := y
          simp only [valMap, Bool.and_eq_true] at h1 h2
          replace he : equiv_map _ _ = true := he
          unfold equiv_map at he
          simp only [Bool.and_eq_true] at he
          simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hs
          simp only [canonDE]
          rw [ih K k k' (by omega) hK h1.1.1 h2.1.1 he.1.1,
            ih V v v' (by omega) hV h1.1.2 h2.1.2 he.1.2, ihs ys (by omega) hK hV h1.2 h2.2 he.2]
    intro T0 a b hs hT0 h10 h20 he
    obtain ⟨hf, -, hnr⟩ := unref_fo_valTy (cs := pCs P) (ss := pSs P)
      (E := foSorts (pCs P) (pSs P)) T0 a
    have hT : FoTy P (unrefTy T0) := hf.trans hT0
    have h1 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 a).2.1.trans h10
    have h2 := (unref_fo_valTy (E := foSorts (pCs P) (pSs P)) T0 b).2.1.trans h20
    generalize unrefTy T0 = T at hT h1 h2 hnr
    clear hf h10 h20 hT0
    cases T
    case RefinementType x U p => exact absurd rfl (hnr x U p)
    case TupleType Ts =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy] at h2
      simp only [FoTy, foTy] at hT
      simp only [Value.TupleV.sizeOf_spec] at hs
      simp only [canonD]
      rw [hl Ts _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1 h2 hq]
    case ADTType sn tps =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy] at h2
      split at h1
      · rename_i Fs hFs
        simp only [hFs, Bool.and_eq_true] at h1 h2
        simp only [Value.ADTV.sizeOf_spec] at hs
        simp only [canonD]
        rw [hl _ _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega)
          (ctorTys_foTys hFs hT) h1.2 h2.2 hq]
      · simp at h1
    case SetType U =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨t', ys, rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [FoTy, foTy] at hT
      simp only [Value.SetV.sizeOf_spec] at hs
      simp only [canonD]
      rw [ha U _ ys (fun x hx => by have := List.sizeOf_lt_of_mem hx; omega) hT h1.1 h2.1 hq.2]
    case MapType K V =>
      cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
      obtain ⟨k', t', ys, d', rfl, hq⟩ := (Inox.Equivalent.eqv_iff _ _).1 he
      simp only [valTy, storedOk, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      simp only [FoTy, foTy, Bool.and_eq_true] at hT
      simp only [Value.MapV.sizeOf_spec] at hs
      simp only [canonD]
      rw [hm K V _ ys (by omega) hT.1 hT.2 h1.1.1.1 h2.1.1.1 hq.2.2.1,
        ih V _ d' (by omega) hT.2 h1.1.1.2 h2.1.1.2 hq.2.2.2]
    all_goals first
      | (simp [FoTy, foTy] at hT; done)
      | (cases a <;> simp only [valTy, baseV, Bool.false_eq_true] at h1
         rw [(Inox.Equivalent.eqv_iff _ _).1 he])

/-- Values of one class at a first-order type have the same normal form. -/
theorem sameW_fo {Ws : Oracle → Prop} {A : Ask} {T : Ty} (hT : FoTy P T)
    {a b : Value} (h : SameW Ws A P T a b) : canonD a = canonD b := by
  induction h with
  | step h =>
    obtain ⟨h1, h2, h | h⟩ := h
    · obtain ⟨l, -, h, -⟩ := h
      exact tr_fo h hT
    · exact ev_fo _ T _ _ (Nat.lt_succ_self _) hT (tcv_valTy h1) (tcv_valTy h2) h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem csame_fo {T : Ty} (hT : FoTy P T) {a b : Value} (h : CSame O P T a b) :
    canonD a = canonD b := sameW_fo hT h

/-! ## The types -/

/-- The first-order types, tuples of types of `ExtT`, and types of functions to such types whose
parameters are of types that the semantics gives exactly the values of type-checked closures. -/
inductive ExtT (O : Oracle) (P : Program) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) : ExtT O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, ExtT O P T) : ExtT O P (.TupleType Ts)
  | fn {Ts : List Ty} {U : Ty} (hTs : ArgsTold (.admitted O P) O P Ts) (hU : ExtT O P U) :
      ExtT O P (.FunctionType Ts U)

/-- Every value of the types `Ts` is one of type-checked closures. Where functions are total, the types
of functions are such: the values that the semantics gives them always have results, which not all
type-checked closures do. -/
def ArgsIn (O : Oracle) (P : Program) (Ts : List Ty) : Prop :=
  ∀ xs, O.have_types P (.Env [] []) xs Ts = true → TCVL O P Ts xs

/-- As `ExtT`, of function types whose parameters are of types of `ArgsIn`: values of one class at such a
type are extensionally equal (`ext_of_csame`), but extensionally equal ones may differ at arguments that
the semantics doesn't type. -/
inductive ExtIn (O : Oracle) (P : Program) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) : ExtIn O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, ExtIn O P T) : ExtIn O P (.TupleType Ts)
  | fn {Ts : List Ty} {U : Ty} (hTs : ArgsIn O P Ts) (hU : ExtIn O P U) :
      ExtIn O P (.FunctionType Ts U)

theorem ExtT.extIn {T : Ty} (h : ExtT O P T) : ExtIn O P T := by
  induction h with
  | fo h => exact .fo h
  | tuple _ ih => exact .tuple ih
  | fn hTs _ ih => exact .fn (fun xs h => (hTs xs).1 h) ih

/-- The types at which the class of a value is that of its results (`csame_iff_sameRes`): the
first-order types, tuples of such types, and types of functions of any arguments to such types. -/
inductive ResultTy (P : Program) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) : ResultTy P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, ResultTy P T) : ResultTy P (.TupleType Ts)
  | fn {Ts : List Ty} {U : Ty} (hU : ResultTy P U) : ResultTy P (.FunctionType Ts U)

theorem ExtIn.resultTy {T : Ty} (h : ExtIn O P T) : ResultTy P T := by
  induction h with
  | fo h => exact .fo h
  | tuple _ ih => exact .tuple ih
  | fn _ _ ih => exact .fn ih

/-- Values of type-checked closures with the same results: of one normal form at a first-order
type, position by position at a tuple type, and at a type of functions, with the same results at
every arguments of type-checked closures, or none. -/
inductive SameRes (O : Oracle) (P : Program) : Ty → Value → Value → Prop where
  | fo {T : Ty} {a b : Value} (hT : FoTy P T) (ha : TCV O P T a) (hb : TCV O P T b)
      (h : canonD a = canonD b) : SameRes O P T a b
  | nil : SameRes O P (.TupleType []) (.TupleV []) (.TupleV [])
  | cons {T : Ty} {Ts : List Ty} {a b : Value} {as bs : List Value} (h : SameRes O P T a b)
      (t : SameRes O P (.TupleType Ts) (.TupleV as) (.TupleV bs)) :
      SameRes O P (.TupleType (T :: Ts)) (.TupleV (a :: as)) (.TupleV (b :: bs))
  | fn {Ts : List Ty} {U : Ty} {f g : Value} (hU : ResultTy P U) (hf : TCV O P (.FunctionType Ts U) f)
      (hg : TCV O P (.FunctionType Ts U) g)
      (h1 : ∀ xs a, TCVL O P Ts xs → Has O P f xs a → ∃ b, Has O P g xs b)
      (h2 : ∀ xs b, TCVL O P Ts xs → Has O P g xs b → ∃ a, Has O P f xs a)
      (h : ∀ xs a b, TCVL O P Ts xs → Has O P f xs a → Has O P g xs b → SameRes O P U a b) :
      SameRes O P (.FunctionType Ts U) f g

theorem SameRes.symm {T : Ty} {a b : Value} (h : SameRes O P T a b) : SameRes O P T b a := by
  induction h with
  | fo hT ha hb h => exact .fo hT hb ha h.symm
  | nil => exact .nil
  | cons _ _ h t => exact .cons h t
  | fn hU hf hg h1 h2 _ ih => exact .fn hU hg hf h2 h1 fun xs a b hx ha hb => ih xs b a hx hb ha

theorem SameRes.tcv {T : Ty} {a b : Value} (h : SameRes O P T a b) : TCV O P T a ∧ TCV O P T b := by
  induction h with
  | fo hT ha hb h => exact ⟨ha, hb⟩
  | nil => exact ⟨.tuple .nil, .tuple .nil⟩
  | cons _ _ h t =>
    obtain ⟨_, e, h1⟩ := tcv_tuple t.1
    cases e
    obtain ⟨_, e, h2⟩ := tcv_tuple t.2
    cases e
    exact ⟨.tuple (.cons h.1 h1), .tuple (.cons h.2 h2)⟩
  | fn _ hf hg => exact ⟨hf, hg⟩

/-- Function values with the same results, as a leaf relation. -/
def resLeaf (O : Oracle) (P : Program) : LeafRel :=
  askLeaf (.admitted O P) P fun Ts U b c => SameRes O P (.FunctionType Ts U) b c

instance [KeepsAdmitted O P] : Takes (.admitted O P) P (some (resLeaf O P)) :=
  inferInstanceAs (Takes _ P (some (askLeaf (.admitted O P) P _)))

theorem trq_resLeaf {T : Ty} {a b : Value} (h : TRq (· = O) P (some (resLeaf O P)) T a b) :
    TCW O P T a ∧ TCW O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.tcv.1.weak, h.tcv.2.weak⟩⟩

theorem tcvl_cons {T : Ty} {Ts : List Ty} {v : Value} {vs : List Value}
    (h : TCVL O P (T :: Ts) (v :: vs)) : TCV O P T v ∧ TCVL O P Ts vs := by
  cases h with | cons h t => exact ⟨h, t⟩

theorem ext_fo (hO : O.Sound) (hEC : O.ExtCoherent) {T : Ty} (hT : FoTy P T) {a b : Value}
    (ha : TCV O P T a) (hb : TCV O P T b) : O.ext_equal P a b = true ↔ canonD a = canonD b :=
  ext_canonD hO hEC (max (sizeOf a) (sizeOf b) + 1) T a b (by omega) (by omega) hT (tcv_valTy ha)
    (tcv_valTy hb)

theorem ext_tuple (hEC : O.ExtCoherent) {xs ys : List Value} :
    O.ext_equal P (.TupleV xs) (.TupleV ys) = all_ext_equal O P xs ys := by
  rw [ext_rhs hEC]
  simp only [Oracle.rhsWith, all_ext_equal_with_answer]

theorem all_ext_cons {x y : Value} {xs ys : List Value} :
    all_ext_equal O P (x :: xs) (y :: ys) = true ↔
      O.ext_equal P x y = true ∧ all_ext_equal O P xs ys = true := by
  simp only [all_ext_equal, Bool.and_eq_true]

theorem has_tcv (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') [KeepsAdmitted O P] {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    {xs : List Value} (hx : TCVL O P Ts xs) {a : Value} (ha : Has O P f xs a) : TCV O P U a := by
  obtain ⟨n, ha⟩ := ha
  exact results_self (worlds_world hO hTW) hf hx ha


/-! ## Classes are the values with the same results -/

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P')

/-- A value related to one with the results of another is related to that one. -/
theorem trq_sameRes {T : Ty} {b c : Value} (h : SameRes O P T b c) : ∀ {a : Value},
    TRq (· = O) P (some (resLeaf O P)) T a b → TRq (· = O) P (some (resLeaf O P)) T a c := by
  induction h with
  | fo hT hb hc he =>
    intro a h
    exact .perm hT (tr_valTy h) (tcv_valTy hc) ((tr_fo h hT).trans he)
  | nil => exact fun h => h
  | cons _ _ ih ihs =>
    intro a h
    obtain ⟨_, _, rfl, e, hl⟩ := tr_tuple_cases h
    cases e
    cases hl with | cons h t =>
    obtain ⟨_, _, e1, e2, t⟩ := tr_tuple_cases (ihs (.tuple t))
    cases e1; cases e2
    exact .tuple (.cons (ih h) t)
  | fn hU hf hg h1 h2 h3 _ =>
    intro a h
    exact .comp (hs := trivial) h (.fn hU hf hg h1 h2 h3) (tcv_closure (trq_resLeaf h).1) (tcv_closure hg)

variable [KeepsAdmitted O P]

include hO in
/-- Function values with the same results give related results at related arguments. -/
theorem resLeaf_ok : LeafOk (· = O) P (some (resLeaf O P)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, askLeaf_keeps (Ws := (· = O)) (by
    rintro _ rfl; exact ⟨hO.toSoundRest, callMono_of_sound hO, inferInstance⟩), ?_⟩
  rintro Ts U b c hbc xs ys hxy hy W hW n r hr
  cases hW
  have hy := leafAsksL_ask.1 hy
  cases hbc with
  | fo h => simp [FoTy, foTy] at h
  | fn _ hb hc h1 h2 h3 =>
    obtain ⟨r', hr'⟩ := h1 ys r hy ⟨n, hr⟩
    have hrr := h3 ys r r' hy ⟨n, hr⟩ hr'
    obtain ⟨N, hN⟩ := hr'
    exact ⟨N, r', fun m hm => (apply_mono_all hO hm c ys).ok hN, fun a ha => trq_sameRes hrr ha⟩

include hO hTW in
/-- Values related both ways with the leaf relation of the same results have the same results. -/
theorem sameRes_of_trq {T : Ty} (hT : ResultTy P T) : ∀ {a b : Value}, TCV O P T a → TCV O P T b →
    TRq (· = O) P (some (resLeaf O P)) T a b → TRq (· = O) P (some (resLeaf O P)) T b a →
      SameRes O P T a b := by
  have hR := runs_of_sound (P := P) hO hTW
  have hl := resLeaf_ok (P := P) hO
  induction hT with
  | fo hT => exact fun ha hb h _ => .fo hT ha hb (tr_fo h hT)
  | @tuple Ts hTs ih =>
    intro a b ha hb h0 h0'
    obtain ⟨xs, ys, rfl, rfl, h⟩ := tr_tuple_cases h0
    obtain ⟨_, _, e1, e2, h'⟩ := tr_tuple_cases h0'
    cases e1; cases e2
    obtain ⟨_, e1, hx⟩ := tcv_tuple ha
    obtain ⟨_, e2, hy⟩ := tcv_tuple hb
    cases e1; cases e2
    clear hTs h0 h0' ha hb
    induction Ts generalizing xs ys with
    | nil => cases h; exact .nil
    | cons T Ts ihl =>
      cases h with | cons h t =>
      cases h' with | cons h' t' =>
      cases hx with | cons hx tx =>
      cases hy with | cons hy ty =>
      exact .cons (ih _ (.head _) hx hy h h') (ihl (fun T hT => @ih T (.tail _ hT)) _ _ t t' tx ty)
  | @fn Ts U hU ih =>
    intro f g hf hg h h'
    refine .fn hU hf hg (fun xs a hx ⟨n, ha⟩ => ?_) (fun xs b hx ⟨n, hb⟩ => ?_) fun xs a b hx ha hb => ?_
    · have hxl := leafAsksL_ask (rel := (resLeaf O P).rel) |>.2 hx
      obtain ⟨m, r, hr, -⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h (tcvl_tr hx) hxl hxl ha
      exact ⟨r, m, hr⟩
    · have hxl := leafAsksL_ask (rel := (resLeaf O P).rel) |>.2 hx
      obtain ⟨m, r, hr, -⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h' (tcvl_tr hx) hxl hxl hb
      exact ⟨r, m, hr⟩
    · have hxl := leafAsksL_ask (rel := (resLeaf O P).rel) |>.2 hx
      have hta := has_tcv hO hTW hf hx ha
      have htb := has_tcv hO hTW hg hx hb
      obtain ⟨n, ha⟩ := ha
      obtain ⟨m, hb⟩ := hb
      obtain ⟨_, r, hr, hab⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h (tcvl_tr hx) hxl hxl ha
      obtain ⟨_, a', ha', hba⟩ := tr_apply_allR (Ws := (· = O)) rfl hR hl h' (tcvl_tr hx) hxl hxl hb
      cases hR.uniq ha ha'
      cases hR.uniq hb hr
      exact ih hta htb hab hba

include hO hTW in
/-- Values of one class have the same results. -/
theorem sameRes_of_csame {T : Ty} (hT : ResultTy P T) : ∀ {a b : Value}, CSame O P T a b →
    SameRes O P T a b := by
  induction hT with
  | fo hT =>
    intro a b hc
    exact .fo hT (csame_self hc).1 (csame_self hc).2 (csame_fo hT hc)
  | @tuple Ts hTs ih =>
    intro a b hc
    obtain ⟨xs, ys, rfl, rfl, h⟩ := csame_tuple_inv hc
    clear hc hTs
    induction Ts generalizing xs ys with
    | nil => cases xs <;> cases ys <;> first | exact .nil | exact h.elim
    | cons T Ts ihl =>
      cases xs <;> cases ys <;> try exact h.elim
      exact .cons (ih _ (.head _) h.1) (ihl (fun T hT => ih T (.tail _ hT)) _ _ h.2)
  | @fn Ts U hU ih =>
    intro f g hc
    refine .fn hU (csame_self hc).1 (csame_self hc).2 (fun xs a hx ⟨n, ha⟩ => ?_)
      (fun xs b hx ⟨n, hb⟩ => ?_) fun xs a b hx ⟨n, ha⟩ ⟨m, hb⟩ => ?_
    · obtain ⟨m, r, hr, -⟩ := (csame_apply_fun hO hTW hx hc).1 n a ha
      exact ⟨r, m, hr⟩
    · obtain ⟨m, r, hr, -⟩ := (csame_apply_fun hO hTW hx hc).2 n b hb
      exact ⟨r, m, hr⟩
    · obtain ⟨m', r, hr, hab⟩ := (csame_apply_fun hO hTW hx hc).1 n a ha
      cases (runs_of_sound (P := P) hO hTW).uniq hb hr
      exact ih hab

include hO hTW in
/-- The leaf relation of the same results relates values both ways. -/
theorem resLeaf_symm : LeafSymm (· = O) P (some (resLeaf O P)) := fun _ _ _ h =>
  trq_symm_of h (fun L hL => by
    cases hL
    refine ⟨fun Ts U a b c hab hba hbc => ?_, fun hs => absurd trivial hs⟩
    have hT : ResultTy P (.FunctionType Ts U) := by
      cases hbc with
      | fo h => simp [FoTy, foTy] at h
      | fn hU => exact .fn hU
    have ha := (trq_fn_asks (fun h => h.tcv) hab rfl rfl).1
    exact trq_sameRes (sameRes_of_trq hO hTW hT hbc.tcv.1 ha hba hab)
      (trq_sameRes hbc.symm (tcv_tr hbc.tcv.2)))

include hO hTW in
/-- Where the program compares functions by their values, values of type-checked closures are of
one class exactly when they have the same results. -/
theorem csame_iff_sameRes (hE : IsExt P) {T : Ty} (hT : ResultTy P T) {a b : Value} :
    CSame O P T a b ↔ SameRes O P T a b :=
  ⟨sameRes_of_csame hO hTW hT, fun h => .step (cstep_ext hE h.tcv.1 h.tcv.2
    ⟨_, leafOks_one (resLeaf_ok hO) (resLeaf_symm hO hTW), trq_sameRes h (tcv_tr h.tcv.1),
      trq_sameRes h.symm (tcv_tr h.tcv.2)⟩)⟩

include hO hTW in
/-- A type-checked function value with the results of another at every argument is of its class. -/
theorem csame_of_results (hE : IsExt P) {T : Ty} (hT : ResultTy P T) {f g : Value} (hf : TCV O P T f)
    (hg : TCV O P T g) (hfc : ∃ ps b e, f = .ClosureV ps b e)
    (h : ∀ xs a, Has O P g xs a ↔ Has O P f xs a) : CSame O P T g f := by
  rw [csame_iff_sameRes hO hTW hE hT]
  cases hT with
  | fo hT =>
    obtain ⟨ps, b, e, rfl⟩ := hfc
    exact absurd (fo_no_closure hT (tcv_valTy hf)) (by simp [contains_function])
  | tuple _ =>
    obtain ⟨ps, b, e, rfl⟩ := hfc
    obtain ⟨_, h, -⟩ := tcv_tuple hf
    cases h
  | fn hU =>
    refine .fn hU hg hf (fun xs a _ ha => ⟨a, (h xs a).1 ha⟩) (fun xs a _ ha => ⟨a, (h xs a).2 ha⟩) ?_
    rintro xs a b hx ha ⟨m, hb⟩
    obtain ⟨n, ha'⟩ := (h xs a).1 ha
    cases (runs_of_sound (P := P) hO hTW).uniq ha' hb
    exact sameRes_of_csame hO hTW hU (.step (cstep_self (has_tcv hO hTW hf hx ⟨n, ha'⟩)))

end

section
variable (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') (hEC : O.ExtCoherent) (hE : IsExt P)
include hO hE hEC

/-- Extensional equality of function values of type-checked closures compares their results at the
arguments that the semantics types. -/
theorem ext_fn_typed {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : TCV O P (.FunctionType Ts U) f) (hg : TCV O P (.FunctionType Ts U) g) :
    O.ext_equal P f g = true ↔ ∀ xs, O.have_types P (.Env [] []) xs Ts = true →
      ((∀ a, ¬Has O P f xs a) ∧ ∀ a, ¬Has O P g xs a) ∨
      ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  obtain ⟨qs, c, e', rfl⟩ := tcv_closure hg
  rw [ext_equal_closure hO hE (hEC P _ _), tcv_params hO.toSoundRest hf]

/-- `ext_fn_typed`, where the parameters are of types that the semantics gives exactly the values of
type-checked closures. -/
theorem ext_fn {Ts : List Ty} {U : Ty} (hTs : ArgsTold (.admitted O P) O P Ts) {f g : Value}
    (hf : TCV O P (.FunctionType Ts U) f) (hg : TCV O P (.FunctionType Ts U) g) :
    O.ext_equal P f g = true ↔ ∀ xs, TCVL O P Ts xs →
      ((∀ a, ¬Has O P f xs a) ∧ ∀ a, ¬Has O P g xs a) ∨
      ∃ a c, Has O P f xs a ∧ Has O P g xs c ∧ O.ext_equal P a c = true := by
  rw [ext_fn_typed hO hEC hE hf hg]
  exact forall_congr' fun xs => imp_congr_left (hTs xs)

variable [KeepsAdmitted O P]

include hTW in
/-- Extensional equality is symmetric. -/
theorem ext_symm {T : Ty} (hT : ExtIn O P T) : ∀ {a b : Value}, TCV O P T a → TCV O P T b →
    O.ext_equal P a b = true → O.ext_equal P b a = true := by
  induction hT with
  | fo hT =>
    intro a b ha hb he
    exact (ext_fo hO hEC hT hb ha).2 ((ext_fo hO hEC hT ha hb).1 he).symm
  | @tuple Ts hTs ih =>
    intro a b ha hb he
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
    rw [ext_tuple hEC] at he ⊢
    clear ha hb hTs
    induction Ts generalizing xs ys with
    | nil => cases hx; cases hy; exact he
    | cons T Ts ihl =>
      cases hx with | cons hx tx =>
      cases hy with | cons hy ty =>
      rw [all_ext_cons] at he ⊢
      exact ⟨ih _ (.head _) hx hy he.1, ihl (fun T hT => ih T (.tail _ hT)) _ tx _ ty he.2⟩
  | @fn Ts U hTs _ ih =>
    intro f g hf hg he
    rw [ext_fn_typed hO hEC hE hf hg] at he
    rw [ext_fn_typed hO hEC hE hg hf]
    intro xs hxt
    have hx := hTs xs hxt
    rcases he xs hxt with h | ⟨a, c, ha, hc, h⟩
    · exact .inl h.symm
    · exact .inr ⟨c, a, hc, ha, ih (has_tcv hO hTW hf hx ha) (has_tcv hO hTW hg hx hc) h⟩

include hTW in
/-- Values of one class are extensionally equal. -/
theorem ext_of_csame {T : Ty} (hT : ExtIn O P T) : ∀ {a b : Value}, CSame O P T a b →
    O.ext_equal P a b = true := by
  induction hT with
  | fo hT =>
    intro a b hc
    exact (ext_fo hO hEC hT (csame_self hc).1 (csame_self hc).2).2 (csame_fo hT hc)
  | @tuple Ts hTs ih =>
    intro a b hc
    obtain ⟨xs, ys, rfl, rfl, h⟩ := csame_tuple_inv hc
    rw [ext_tuple hEC]
    clear hc hTs
    induction Ts generalizing xs ys with
    | nil => cases xs <;> cases ys <;> first | (simp only [all_ext_equal]; done) | exact h.elim
    | cons T Ts ihl =>
      cases xs <;> cases ys <;> try exact h.elim
      rw [all_ext_cons]
      exact ⟨ih _ (.head _) h.1, ihl (fun T hT => ih T (.tail _ hT)) _ _ h.2⟩
  | @fn Ts U hTs _ ih =>
    intro f g hc
    rw [ext_fn_typed hO hEC hE (csame_self hc).1 (csame_self hc).2]
    intro xs hxt
    have hx := hTs xs hxt
    obtain ⟨h1, h2⟩ := csame_apply_fun hO hTW hx hc
    by_cases hx : ∃ a, Has O P f xs a
    · obtain ⟨a, n, ha⟩ := hx
      obtain ⟨m, r, hr, hab⟩ := h1 n a ha
      exact .inr ⟨a, r, ⟨n, ha⟩, ⟨m, hr⟩, ih hab⟩
    · exact .inl ⟨fun a ha => hx ⟨a, ha⟩, fun r ⟨n, hr⟩ =>
        let ⟨m, a, ha, _⟩ := h2 n r hr; hx ⟨a, m, ha⟩⟩

include hTW in
/-- Values of type-checked closures that are extensionally equal have the same results, where the
semantics types only values of type-checked closures at the types of the arguments. -/
theorem sameRes_of_ext {T : Ty} (hT : ExtT O P T) : ∀ {a b : Value}, TCV O P T a → TCV O P T b →
    O.ext_equal P a b = true → SameRes O P T a b := by
  induction hT with
  | fo hT => exact fun ha hb he => .fo hT ha hb ((ext_fo hO hEC hT ha hb).1 he)
  | @tuple Ts hTs ih =>
    intro a b ha hb he
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
    rw [ext_tuple hEC] at he
    clear ha hb hTs
    induction Ts generalizing xs ys with
    | nil => cases hx; cases hy; exact .nil
    | cons T Ts ihl =>
      cases hx with | cons hx tx =>
      cases hy with | cons hy ty =>
      rw [all_ext_cons] at he
      exact .cons (ih _ (.head _) hx hy he.1) (ihl (fun T hT => ih T (.tail _ hT)) _ tx _ ty he.2)
  | @fn Ts U hTs hU ih =>
    intro f g hf hg he
    rw [ext_fn hO hEC hE hTs hf hg] at he
    refine .fn hU.extIn.resultTy hf hg (fun xs a hx ha => ?_) (fun xs b hx hb => ?_) fun xs a b hx ha hb => ?_
    all_goals rcases he xs hx with h | ⟨a', b', ha', hb', h⟩
    · exact absurd ha (h.1 a)
    · exact ⟨b', hb'⟩
    · exact absurd hb (h.2 b)
    · exact ⟨a', ha'⟩
    · exact absurd ha (h.1 a)
    · obtain ⟨n, ha⟩ := ha
      obtain ⟨m, hb⟩ := hb
      obtain ⟨n', ha'⟩ := ha'
      obtain ⟨m', hb'⟩ := hb'
      cases (runs_of_sound (P := P) hO hTW).uniq ha ha'
      cases (runs_of_sound (P := P) hO hTW).uniq hb hb'
      exact ih (has_tcv hO hTW hf hx ⟨n, ha⟩) (has_tcv hO hTW hg hx ⟨m, hb⟩) h

include hTW in
/-- Where the program compares functions by their values, values of type-checked closures are
extensionally equal exactly when they are of one class. -/
theorem ext_iff_csame {T : Ty} (hT : ExtT O P T) {a b : Value} (ha : TCV O P T a)
    (hb : TCV O P T b) : O.ext_equal P a b = true ↔ CSame O P T a b :=
  ⟨fun h => (csame_iff_sameRes hO hTW hE hT.extIn.resultTy).2 (sameRes_of_ext hO hTW hEC hE hT ha hb h),
    ext_of_csame hO hTW hEC hE hT.extIn⟩

end

end Inox.Joined
