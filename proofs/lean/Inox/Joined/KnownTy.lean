/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.AdmissibleIff
public import Inox.Joined.Read
public import Inox.Joined.SameUpto
public import Inox.Joined.ShTy
public import Inox.Joined.TypedTy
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
# Types that Inox gives exactly to their type-checked values, functions of any order included

Where functions are partial, Inox gives the types of `knTy` exactly to the values of type-checked
closures of them (`has_type_kn`): types of `shTy`, tuples of types of `knTy`, and types of functions
between them, whose parameters may be functions too. A value of a function type must take equal
arguments to equal results (`congruent`), which every type-checked closure does (`same_results`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge

set_option linter.unusedSectionVars false

/-- Types whose values, for any answers to the questions that agree with determination, are values of
type-checked closures: of `tcvTy`, and sets and maps of keys that the semantics compares as values. -/
def openTy (ss : List ADTSort) (E : List Id) : Ty → Bool
  | .SetType T => keyTy T
  | .MapType K V => keyTy K && tcvTy ss E V
  | T => tcvTy ss E T

mutual
/-- Types of `shTy`, tuples of types of `knTy`, and functions between them. -/
def knTy (ss : List ADTSort) (S E : List Id) : Ty → Bool
  | .FunctionType Ts U => knTys ss S E Ts && knTy ss S E U
  | .TupleType Ts => knTys ss S E Ts
  | T => shTy ss S (fun _ => true) T && openTy ss E T
/-- `knTy` of each type. -/
def knTys (ss : List ADTSort) (S E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => knTy ss S E T && knTys ss S E Ts
end

mutual
/-- Types whose values are told apart by what evaluation finds of them (`SameTy`): first-order
types, tuples, and functions of parameters of `knTy` to such results. -/
def sameTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => knTys ss (shSorts cs ss) (tcvSorts cs ss) Ts && sameTy cs ss U
  | .TupleType Ts => sameTys cs ss Ts
  | T => foTy ss (foSorts cs ss) T
/-- `sameTy` of each type. -/
def sameTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => sameTy cs ss T && sameTys cs ss Ts
end

mutual
/-- Types of `sameTy` whose functions have parameters of `shTy` only, whose typings don't ask that
functions terminate: their values are told apart where functions are total too (`sameTy_of_congTy`). -/
def congTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (fun T => shTy ss (shSorts cs ss) (fun _ => true) T &&
      knTy ss (shSorts cs ss) (tcvSorts cs ss) T) && congTy cs ss U
  | .TupleType Ts => congTys cs ss Ts
  | T => foTy ss (foSorts cs ss) T
/-- `congTy` of each type. -/
def congTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => congTy cs ss T && congTys cs ss Ts
end

mutual
/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial, or where the type has no function values (`typed_of_flat`): of
`argTyOk0`, tuples, sets and maps of such types, whose elements and keys equality compares as values
(`elemTy`), and function values of such results. The parameters and the results of the function
values are of types whose values evaluation tells apart (`sameTy`), and the values that Inox gives
the types of the parameters are values of type-checked closures (`tcvTy`, `knTy`). -/
def flatTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => Ts.all (fun T => (tcvTy ss (tcvSorts cs ss) T ||
      knTy ss (shSorts cs ss) (tcvSorts cs ss) T) && sameTy cs ss T) && flatTy cs ss U && sameTy cs ss U
  | .TupleType Ts => flatTys cs ss Ts
  | .SetType T => elemTy T && argTyOk0 cs ss T
  | .MapType K V => elemTy K && argTyOk0 cs ss K && flatTy cs ss V
  | T => argTyOk0 cs ss T
/-- `flatTy` of each type. -/
def flatTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => flatTy cs ss T && flatTys cs ss Ts
end

mutual
/-- The values of the type keep no function values, where it is of `flatTy`. -/
def noFun : Ty → Bool
  | .FunctionType _ _ => false
  | .TupleType Ts => noFuns Ts
  | .MapType _ V => noFun V
  | _ => true
/-- `noFun` of each type. -/
def noFuns : List Ty → Bool
  | [] => true
  | T :: Ts => noFun T && noFuns Ts
end

theorem knTys_iff {ss : List ADTSort} {S E : List Id} : ∀ {Ts : List Ty},
    knTys ss S E Ts = true ↔ ∀ T ∈ Ts, knTy ss S E T = true
  | [] => by simp [knTys]
  | T :: Ts => by simp [knTys, knTys_iff (Ts := Ts)]

theorem sameTys_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    sameTys cs ss Ts = true ↔ ∀ T ∈ Ts, sameTy cs ss T = true
  | [] => by simp [sameTys]
  | T :: Ts => by simp [sameTys, sameTys_iff (Ts := Ts)]

theorem congTys_iff {cs : List Constructor} {ss : List ADTSort} : ∀ {Ts : List Ty},
    congTys cs ss Ts = true ↔ ∀ T ∈ Ts, congTy cs ss T = true
  | [] => by simp [congTys]
  | T :: Ts => by simp [congTys, congTys_iff (Ts := Ts)]

theorem knTy_same {cs : List Constructor} {ss : List ADTSort} : ∀ (T : Ty),
    knTy ss (shSorts cs ss) (tcvSorts cs ss) T = true → sameTy cs ss T = true
  | .FunctionType Ts U, h => by
    simp only [knTy, sameTy, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, knTy_same U h.2⟩
  | .TupleType Ts, h => by
    simp only [knTy, sameTy, knTys_iff, sameTys_iff] at h ⊢
    exact fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knTy_same T (h T hT)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knTy, sameTy, Bool.and_eq_true] at h ⊢; exact sh_fo h.1

theorem knTy_erase {ss : List ADTSort} {S E : List Id} : ∀ (T : Ty), knTy ss S E T = true → erase T = T
  | .FunctionType Ts U, h => by
    simp only [knTy, Bool.and_eq_true, knTys_iff] at h
    simp only [erase, knTy_erase U h.2, erase_all_id fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knTy_erase T (h.1 T hT)]
  | .TupleType Ts, h => by
    simp only [knTy, knTys_iff] at h
    simp only [erase, erase_all_id fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      knTy_erase T (h T hT)]
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [knTy, Bool.and_eq_true] at h; exact sh_erase h.1

variable {O : Oracle} {P : Program}

/-- The types of `knTy` in the program. -/
abbrev Kn (P : Program) (T : Ty) : Prop :=
  knTy (pSs P) (shSorts (pCs P) (pSs P)) (tcvSorts (pCs P) (pSs P)) T = true

theorem tcvla_iff_forall₂ {A : Ask} : ∀ {Ts : List Ty} {xs : List Value},
    TCVLA A P Ts xs ↔ List.Forall₂ (fun v T => TCVA A P T v) xs Ts
  | [], [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | [], _ :: _ | _ :: _, [] => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | T :: Ts, x :: xs => by
    rw [List.forall₂_cons, ← tcvla_iff_forall₂]
    exact ⟨fun h => by cases h with | cons h t => exact ⟨h, t⟩, fun h => .cons h.1 h.2⟩

/-- What Inox answers `true`, any answers that agree with determination may. -/
theorem openAns_true (hTW : O.Answered) {q : Question} (hx : ¬q.IsExt) (h : O.answer q = true) :
    openAns O q = true := by
  simp only [openAns, decide_eq_true_eq]
  intro hf
  cases hTW.detC_functional (hTW.true_detC _ hx h) hf

/-- Types whose values are values of type-checked closures, whatever the answers to the questions
that agree with determination. -/
def OpenTcv (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ E v, openAns O (.has_type P (.Env [] E) v T) = true → TCV O P T v

section
variable [KeepsAdmitted O P] (hO : O.Sound) (hTW : O.TypingWF P)
include hO hTW

omit hO in
theorem tcvl_of_openTcv {Ts : List Ty} (hT : ∀ T ∈ Ts, OpenTcv O P T) {E : List Binding} :
    ∀ {Us : List Ty} {xs : List Value}, (∀ T ∈ Us, T ∈ Ts) →
      openAns O (.have_types P (.Env [] E) xs Us) = true → TCVL O P Us xs
  | [], [], _, _ => .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith] at h; cases h
  | T :: Us, x :: xs, hs, h => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact .cons (hT T (hs T (.head _)) E x h.1)
      (tcvl_of_openTcv hT (fun U hU => hs U (.tail _ hU)) h.2)

theorem openTcv_tcvTy {T : Ty} (hT : tcvTy (pSs P) (tcvSorts (pCs P) (pSs P)) T = true)
    (hE : erase T = T) : OpenTcv O P T := by
  intro E v h
  obtain ⟨fs, cs, ss, is, eqs, ft⟩ := P
  have := tcv_of_typed (A := .admitted O (.Program fs cs ss is eqs ft)) hO hTW v [] T E (by rw [QEquiv.resolveT_nil, hE]; exact hT) (open_type hTW h)
  rwa [QEquiv.resolveT_nil, hE] at this

theorem keyTy_openTcv {T : Ty} (hT : keyTy T = true) : OpenTcv O P T :=
  openTcv_tcvTy hO hTW (by cases T <;> simp_all [keyTy, tcvTy]) (by cases T <;> simp_all [keyTy, erase])

omit hTW in
theorem keyTy_distinct {T : Ty} (hT : keyTy T = true) {xs : List Value}
    (hx : ∀ x ∈ xs, TCV O P T x) {n : Int} (h : distinct_values O P n xs = .Ok true) :
    prims_distinct xs = true := by
  have hF : FoTy P T := by cases T <;> simp_all [keyTy, FoTy, foTy]
  have hv := fun x hm => tcv_valTy (hx x hm)
  exact (prims_nodup_iff fun x hm => (keyTy_val hT (hv x hm)).2).2 ((distinct_key hO hT hF hv).1 h)

omit hO in
theorem open_all {T : Ty} (hT : OpenTcv O P T) {E : List Binding} : ∀ {xs : List Value},
    openAns O (.all_have_type P (.Env [] E) xs T) = true → ∀ x ∈ xs, TCV O P T x
  | [], _ => by simp
  | x :: xs, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hT E _ h.1
    · exact open_all hT h.2 y hy

omit hO in
theorem open_map {K V : Ty} (hK : OpenTcv O P K) (hV : OpenTcv O P V) {E : List Binding} :
    ∀ {xs : List MapEntry}, openAns O (.map_has_type P (.Env [] E) xs K V) = true →
      ∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P K k ∧ TCV O P V w
  | [], _ => by simp
  | .MapEntry x y :: xs, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    intro k w hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ⟨hK E _ h.1.1, hV E _ h.1.2⟩
    · exact open_map hK hV h.2 k w hm

theorem openTcv_open : ∀ {T : Ty}, openTy (pSs P) (tcvSorts (pCs P) (pSs P)) T = true →
    erase T = T → OpenTcv O P T
  | .SetType U, hT, hE => fun E v h => by
    simp only [openTy] at hT
    replace h := open_type hTW h
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht, ha, n, hd⟩ := h
    rw [env_types, resolve_empty hO] at ht
    have hx := open_all hTW (keyTy_openTcv hO hTW hT) ha
    exact .set (hA := ⟨⟨n, hd⟩⟩) (tcve_iff.2 hx) (by
      simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ht, keyTy_distinct hO hT hx hd⟩)
  | .MapType K V, hT, hE => fun E v h => by
    simp only [openTy, Bool.and_eq_true] at hT
    simp only [erase, Ty.MapType.injEq] at hE
    replace h := open_type hTW h
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hk, ht⟩, hd, hm, n, hn⟩ := h
    rw [env_types, resolve_empty hO] at hk ht
    have hV := openTcv_tcvTy hO hTW hT.2 hE.2
    have hx := open_map hTW (keyTy_openTcv hO hTW hT.1) hV hm
    refine .map (hA := ⟨⟨n, hn⟩⟩) (tcvm_iff.2 hx) (hV E _ hd) ⟨?_, ht⟩
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hk, keyTy_distinct hO hT.1 (fun k hk => ?_) hn⟩
    rw [map_keys_eq] at hk
    obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.mp hk
    exact (hx a b he).1
  | .IntegerType, h, hE | .BooleanType, h, hE | .UnitType, h, hE | .CharType, h, hE
  | .RealType, h, hE | .StringType, h, hE | .BVType _ _, h, hE | .FPType _ _, h, hE
  | .RoundingModeType, h, hE | .TypeParameter _, h, hE | .TupleType _, h, hE | .BagType _, h, hE
  | .FunctionType _ _, h, hE | .ADTType _ _, h, hE | .PropType, h, hE | .PiType _ _, h, hE
  | .SigmaType _ _, h, hE | .RefinementType _ _ _, h, hE =>
    openTcv_tcvTy hO hTW (by simpa only [openTy] using h) hE

/-- The values that any answers give a type of `knTy` are values of type-checked closures of it. -/
theorem kn_open : ∀ (T : Ty), Kn P T → OpenTcv O P T
  | .FunctionType Ts U, h => openTcv_tcvTy hO hTW (by simp only [tcvTy]) (knTy_erase _ h)
  | .TupleType Ts, h => fun E v hv => by
    simp only [Kn, knTy, knTys_iff] at h
    replace hv := open_type hTW hv
    simp only [Oracle.rhsWith] at hv
    cases v <;> simp only [Bool.false_eq_true] at hv
    exact .tuple (tcvl_of_openTcv hTW (fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      kn_open T (h T hT)) (fun _ h => h) hv)
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    exact openTcv_open hO hTW h.2 (sh_erase h.1)

omit [KeepsAdmitted O P] hO hTW in
theorem tcvl_iff_forall₂ {Ts : List Ty} {xs : List Value} :
    TCVL O P Ts xs ↔ List.Forall₂ (fun v T => TCV O P T v) xs Ts := tcvla_iff_forall₂

theorem argsTold_of {Ts : List Ty}
    (h : ∀ T ∈ Ts, ∀ v, O.has_type P (.Env [] []) v T = true ↔ TCV O P T v) : ArgsTold (.admitted O P) O P Ts :=
  fun xs => by
    rw [Inox.Lowered.have_types_iff hO hTW, tcvla_iff_forall₂]
    exact forall₂_congr_mem fun a _ T hT => h T hT a

/-- Types whose values are values of type-checked closures for any answers that agree with
determination (`OpenTcv`), and that Inox gives exactly to these, are given so by any such answers. -/
theorem argsTold_with {qa : Question → Bool} (hqa : O.ConsistentC qa) {Ts : List Ty}
    (hk : ∀ T ∈ Ts, OpenTcv O P T)
    (h : ∀ T ∈ Ts, ∀ v, O.has_type P (.Env [] []) v T = true ↔ TCV O P T v) :
    ArgsTold (.admitted O P) (O.withAnswers qa) P Ts := fun xs => by
  have hq : (O.withAnswers qa).have_types P (.Env [] []) xs Ts =
      qa (.have_types P (.Env [] []) xs Ts) :=
    congrFun (Oracle.answer_withAnswers (O := O) qa) (.have_types P (.Env [] []) xs Ts)
  rw [hq]
  refine ⟨fun hx => tcvl_of_openTcv hTW hk (fun _ h => h) (openAns_of hqa hx), fun hx => ?_⟩
  exact hqa.2 _ _ (hTW.true_detC (.have_types P (.Env [] []) xs Ts) (by simp [Question.IsExt])
    ((argsTold_of hO hTW h xs).2 hx))

/-- Types of `sameTy` are of `SameTy`, where Inox gives the parameters of their functions exactly to
the values of type-checked closures, with any answers that agree with determination. -/
theorem sameTy_of {qa : Question → Bool} (hqa : O.ConsistentC qa) : ∀ (T : Ty), (∀ U, sizeOf U < sizeOf T → Kn P U →
      ∀ v, O.has_type P (.Env [] []) v U = true ↔ TCV O P U v) →
    sameTy (pCs P) (pSs P) T = true → SameTy (.admitted O P) (O.withAnswers qa) P T
  | .FunctionType Ts U, hk, h => by
    simp only [sameTy, Bool.and_eq_true, knTys_iff] at h
    simp only [Ty.FunctionType.sizeOf_spec] at hk
    exact .of_step (.fn (argsTold_with hO hTW hqa (fun T hT => kn_open hO hTW T (h.1 T hT)) fun T hT => hk T
      (by have := List.sizeOf_lt_of_mem hT; omega) (h.1 T hT))
      (sameTy_of hqa U (fun V hV => hk V (by omega)) h.2))
  | .TupleType Ts, hk, h => by
    simp only [sameTy, sameTys_iff] at h
    simp only [Ty.TupleType.sizeOf_spec] at hk
    exact .of_step (.tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      sameTy_of hqa T (fun V hV => hk V (by omega)) (h T hT))
  | .IntegerType, _, h | .BooleanType, _, h | .UnitType, _, h | .CharType, _, h | .RealType, _, h
  | .StringType, _, h | .BVType _ _, _, h | .FPType _ _, _, h | .RoundingModeType, _, h
  | .TypeParameter _, _, h | .SetType _, _, h | .BagType _, _, h | .MapType _ _, _, h
  | .ADTType _ _, _, h | .PropType, _, h | .PiType _ _, _, h | .SigmaType _ _, _, h
  | .RefinementType _ _ _, _, h => .of_step (.fo (by simpa only [sameTy] using h))

include hTW in
/-- A type-checked closure whose parameters and results are of `SameTyW` is congruent, where the
arguments that Inox types, with any answers that agree with determination, are values of type-checked
closures. -/
theorem congruent_of_tcv {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hTs : ∀ qa, O.ConsistentC qa → ∀ T ∈ Ts, SameTyW False True (.admitted O P) (O.withAnswers qa) P T)
    (hU : ∀ qa, O.ConsistentC qa →
      SameTyW True (∀ T ∈ Ts, FoTy P T) (.admitted O P) (O.withAnswers qa) P U)
    (hA : ∀ xs, openAns O (.have_types P (.Env [] []) xs Ts) = true → TCVL O P Ts xs) :
    O.congruent P f = true := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  refine congruent_of_takesSame hTW fun qa hqa vs ws hv hw h => ?_
  have hS := Oracle.soundRest_withAnswers hO.toSoundRest qa
  have := KeepsAdmitted.collsWith (P := P) hqa
  have hq : ∀ xs, (O.withAnswers qa).have_types P (.Env [] []) xs Ts = true →
      TCVL O P Ts xs := fun xs hx =>
    hA xs (openAns_of hqa (by
      rw [← hx]
      exact (congrFun (Oracle.answer_withAnswers (O := O) qa)
        (.have_types P (.Env [] []) xs Ts)).symm))
  rw [tcv_params hS hf] at hv hw
  by_cases hfo : ∀ T ∈ Ts, FoTy P T
  · exact same_results_fo hS (callMono_withAnswers hO qa) (applyMono_withAnswers hO qa)
      (sameUpto_sameR hS) hf hfo ((hU qa hqa).mono id fun _ => trivial) (hq _ hv) (hq _ hw) h
  · exact same_results hS (callMono_withAnswers hO qa) (applyMono_withAnswers hO qa)
      (sameUpto_sameR hS) hf (hTs qa hqa) ((hU qa hqa).mono id hfo) (hq _ hv) (hq _ hw) h

/-- Types of `congTy` are of `SameTy` with any answers that agree with determination, whether or not
functions are total. -/
theorem sameTy_of_congTy {qa : Question → Bool} (hqa : O.ConsistentC qa) : ∀ (T : Ty),
    congTy (pCs P) (pSs P) T = true → SameTy (.admitted O P) (O.withAnswers qa) P T
  | .FunctionType Ts U, h => by
    simp only [congTy, Bool.and_eq_true, List.all_eq_true] at h
    exact .of_step (.fn (argsTold_with hO hTW hqa (fun T hT => kn_open hO hTW T (h.1 T hT).2) fun T hT v =>
      (has_type_sh hO hTW hTW _ T v [] (Nat.lt_succ_self _) (h.1 T hT).1).trans
        ⟨tcv_of_sh hO _ _ _ (Nat.lt_succ_self _) (h.1 T hT).1, tcv_valTy⟩)
      (sameTy_of_congTy hqa U h.2))
  | .TupleType Ts, h => by
    simp only [congTy, congTys_iff] at h
    exact .of_step (.tuple fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      sameTy_of_congTy hqa T (h T hT))
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h | .SetType _, h | .BagType _, h | .MapType _ _, h | .ADTType _ _, h
  | .PropType, h | .PiType _ _, h | .SigmaType _ _, h | .RefinementType _ _ _, h =>
    .of_step (.fo (by simpa only [congTy] using h))

/-- A type-checked closure is congruent where its parameters and its results are of `congTy`,
whether or not functions are total. -/
theorem congruent_of_congTy {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hT : tcvTys (pSs P) (tcvSorts (pCs P) (pSs P)) Ts = true) (hE : erase_all Ts = Ts)
    (hTs : congTys (pCs P) (pSs P) Ts = true) (hU : congTy (pCs P) (pSs P) U = true) :
    O.congruent P f = true :=
  congruent_of_tcv hO hTW hf
    (fun _ hqa T hm => (sameTy_of_congTy hO hTW hqa T (congTys_iff.1 hTs T hm)).mono id False.elim)
    (fun _ hqa => (sameTy_of_congTy hO hTW hqa U hU).mono False.elim False.elim)
    fun _ h => tcvl_of_openTcv hTW (fun T hm => openTcv_tcvTy hO hTW (tcvTys_all.mp hT T hm)
      (he hE hm)) (fun _ h => h) h
where
  he : ∀ {Ts : List Ty}, erase_all Ts = Ts → ∀ {T : Ty}, T ∈ Ts → erase T = T
    | _ :: _, h, _, .head _ => by simp only [erase_all, List.cons.injEq] at h; exact h.1
    | _ :: _, h, _, .tail _ hm => by
      simp only [erase_all, List.cons.injEq] at h; exact he h.2 hm

/-- Where functions are partial, a type-checked closure of a type of functions, whose parameters and
results are of `SameTy`, is of the type, if its results are of the type of the results. -/
theorem has_type_fn_of_tcv (hP : Inox.Typing.PartialFns P) {Ts : List Ty} {U : Ty} {f : Value}
    {E : List Binding} (hf : TCV O P (.FunctionType Ts U) f)
    (hTs : ∀ qa, O.ConsistentC qa → ∀ T ∈ Ts, SameTy (.admitted O P) (O.withAnswers qa) P T)
    (hU : ∀ qa, O.ConsistentC qa → SameTy (.admitted O P) (O.withAnswers qa) P U) (hA : ∀ E xs, openAns O (.have_types P (.Env [] E) xs Ts) = true → TCVL O P Ts xs)
    (hr : ∀ r, TCV O P U r → O.has_type P (.Env [] E) r U = true)
    (hEr : erase (.FunctionType Ts U) = .FunctionType Ts U) :
    O.has_type P (.Env [] E) f (.FunctionType Ts U) = true := by
  have hc := congruent_of_tcv hO hTW hf (fun qa hqa T hT => (hTs qa hqa T hT).mono id False.elim)
    (fun qa hqa => (hU qa hqa).mono False.elim False.elim) (hA [])
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  have hE := hEr
  simp only [erase, Ty.FunctionType.injEq] at hE
  refine (Inox.Lowered.has_type_fn hO hTW).mpr ⟨ps, b, e, rfl, ?_, ?_,
    Inox.Typing.function_terminates_of_partial hO hP, hc, ?_⟩
  · rw [tcv_params hO.toSoundRest hf, env_types, resolve_all_empty hO, hE.1]
  · refine hTW.detC (.function_has_type P (.Env [] E) (.ClosureV ps b e) Ts U) _
      (hTW.step fun qa hqa => ?_)
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    simp only [env_types, env_vars, resolve_all_empty hO, resolve_empty hO, hE.1, hE.2, Bool.and_self]
    by_cases ha : apply_with O qa P true fuel (.ClosureV ps b e) vs = .Ok r
    · cases hv : qa (.have_types P (.Env [] E) vs Ts)
      · simp
      · have hd := hTW.true_detC (.has_type P (.Env [] E) r U) (by simp [Question.IsExt])
          (hr r (apply_with_tcv' hO hqa hf (hA E vs (openAns_of hqa hv)) ha))
        simp [hqa.2 _ _ hd]
    · simp [ha]
  · rw [env_types, resolve_empty hO]
    exact admitted_of_tcv (noOpaque_of_admits hTW.admits) hEr hf

/-- Where functions are partial, Inox gives the types of `knTy` exactly to the values of type-checked
closures of them. -/
theorem has_type_kn (hP : Inox.Typing.PartialFns P) : ∀ (T : Ty), Kn P T →
    ∀ (E : List Binding) (v : Value), O.has_type P (.Env [] E) v T = true ↔ TCV O P T v
  | .FunctionType Ts U, h, E, v => by
    have hEr := knTy_erase _ h
    simp only [Kn, knTy, Bool.and_eq_true, knTys_iff] at h
    have ihs : ∀ T ∈ Ts, ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      has_type_kn hP T (h.1 T hT)
    constructor
    · intro hv
      obtain ⟨ps, b, e, rfl, -, -, -, -, ha⟩ := (Inox.Lowered.has_type_fn hO hTW).mp hv
      rw [env_types, resolve_empty hO] at ha
      have := AdmitsCaptured.tcv (A := .admitted O P) hO.toSoundRest ha
      rwa [hEr] at this
    · intro hv
      exact has_type_fn_of_tcv hO hTW hP hv
        (fun qa hqa T hT => sameTy_of hO hTW hqa T (fun V hV hk v =>
          have := List.sizeOf_lt_of_mem hT
          has_type_kn hP V hk [] v) (knTy_same T (h.1 T hT)))
        (fun qa hqa => sameTy_of hO hTW hqa U (fun V hV hk v => has_type_kn hP V hk [] v) (knTy_same U h.2))
        (fun E xs hx => tcvl_of_openTcv hTW (fun T hT => kn_open hO hTW T (h.1 T hT))
          (fun _ h => h) hx)
        (fun r hr => (has_type_kn hP U h.2 E r).mpr hr) hEr
  | .TupleType Ts, h, E, v => by
    simp only [Kn, knTy, knTys_iff] at h
    have ihs : ∀ T ∈ Ts, ∀ E v, O.has_type P (.Env [] E) v T = true ↔ TCV O P T v := fun T hT =>
      have := List.sizeOf_lt_of_mem hT
      has_type_kn hP T (h T hT)
    rw [Inox.Lowered.has_type_tuple hO hTW]
    constructor
    · rintro ⟨vs, rfl, h⟩
      exact .tuple (tcvla_iff_forall₂.mpr ((forall₂_congr_mem fun a _ T hT => ihs T hT E a).mp h))
    · intro hv
      obtain ⟨vs, rfl, h⟩ := tcv_tuple hv
      exact ⟨vs, rfl, (forall₂_congr_mem fun a _ T hT => ihs T hT E a).mpr (tcvla_iff_forall₂.mp h)⟩
  | .IntegerType, h, E, v | .BooleanType, h, E, v | .UnitType, h, E, v | .CharType, h, E, v
  | .RealType, h, E, v | .StringType, h, E, v | .BVType _ _, h, E, v | .FPType _ _, h, E, v
  | .RoundingModeType, h, E, v | .TypeParameter _, h, E, v | .SetType _, h, E, v
  | .BagType _, h, E, v | .MapType _ _, h, E, v | .ADTType _ _, h, E, v | .PropType, h, E, v
  | .PiType _ _, h, E, v | .SigmaType _ _, h, E, v | .RefinementType _ _ _, h, E, v => by
    simp only [Kn, knTy, Bool.and_eq_true] at h
    exact (has_type_sh hO hTW hTW _ _ v E (Nat.lt_succ_self _) h.1).trans
      ⟨tcv_of_sh hO _ _ _ (Nat.lt_succ_self _) h.1, tcv_valTy⟩
termination_by T => sizeOf T

end
end Inox.Joined
