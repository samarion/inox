/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTR
import Inox.Joined.Stored

/-!
# Values of type-checked closures

A value of the type `T` is, for the proofs, one of `TCV` at `T` without its refinements: its
closures, at any depth, have bodies that type check (`tcE`), and capture such values at their
types. Its datatypes with an equality of their own carry the typing of this equality (`EqEv`). They
are related to themselves (`tcv_tr`): `TR` by its syntactic cases only.

`TCVA` also asks of the closures and the bags of a value what `A` says: nothing for `TCV`, which
doesn't read the oracle, and what `semantics.md` checks for `TCAd`, of whose closures the semantics
admits each one, at any depth. The values that `semantics.md` admits are values of `TCAd`
(`tcad_of_admissible`).
-/

namespace Inox.Joined

open Inox.Semantics

variable {Ws : Oracle → Prop} {O : Oracle} {P : Program} {l : Leaf}

/-- The types of a context without their refinements. -/
theorem ibVarTy_map_erase (x : Id) : ∀ Γ : List (Id × Ty),
    ibVarTy (Γ.map fun p => (p.1, erase p.2)) x = (ibVarTy Γ x).map erase
  | [] => rfl
  | (y, U) :: Γ => by
    simp only [List.map_cons, ibVarTy]
    split
    · rfl
    · exact ibVarTy_map_erase x Γ

/-- What values of type-checked closures are asked beyond their types: `clo` of each closure at its
type, and, if `bags`, that bags have positive counts of elements of types with an equality. -/
structure Ask where
  clo : Ty → Value → Prop
  bags : Prop

/-- Nothing beyond the types. -/
@[reducible] def Ask.none : Ask := ⟨fun _ _ => True, False⟩

/-- What `semantics.md` asks: that it admits each closure, and what it checks of bags. -/
@[reducible] def Ask.admitted (O : Oracle) (P : Program) : Ask :=
  ⟨fun T v => Inox.Semantics.admitted O P T v = true, True⟩

/-- `p` holds, as an instance. -/
class Asked (p : Prop) : Prop where
  out : p

instance : Asked True := ⟨trivial⟩
instance {p : Prop} : Asked (False → p) := ⟨False.elim⟩

mutual
/-- `v` is a value of `T` whose closures have type-checked bodies, as far as `TR` goes by its
syntactic cases, with what `A` asks of closures and bags. -/
inductive TCVA (A : Ask) (P : Program) : Ty → Value → Prop where
  | base {T : Ty} {v : Value} (h : baseV T v = true) : TCVA A P T v
  | tuple {Ts : List Ty} {xs : List Value} (h : TCVLA A P Ts xs) : TCVA A P (.TupleType Ts) (.TupleV xs)
  | adt {s : Id} {tps : List Ty} {c : Id} {t : List Ty} {xs : List Value} {Fs : List Ty}
      (hF : ctorTys (pCs P) (pSs P) s tps c = some Fs) (h : TCVLA A P (erase_all Fs) xs)
      (heq : sortEq (pSs P) s = true → EqEv P s tps Fs) (hta : t = tps) :
      TCVA A P (.ADTType s tps) (.ADTV c t xs)
  | prop {e : Expr} {tys : List TypeBinding} {vs : List Binding} (Γ : List (Id × Ty))
      (hfv : ∀ z ∈ fvE e, (ibVarTy Γ z).isSome = true) (hbd : CtxBound Γ vs e)
      (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCVA A P (erase T) a) :
      TCVA A P .PropType (.PropV e (.Env tys vs))
  | set {T t : Ty} {xs : List Value} (h : TCVEA A P T xs) (hok : storedOk T t xs = true) :
      TCVA A P (.SetType T) (.SetV t xs)
  | bag {T t : Ty} {xs : List BagEntry} (h : TCVBA A P T xs) (ht : erase t = erase T)
      [hc : Asked (A.bags → eqTy (pSs P) (eqSorts (pCs P) (pSs P) true) true (erase T) = true)] :
      TCVA A P (.BagType T) (.BagV t xs)
  | map {K V k t : Ty} {xs : List MapEntry} {d : Value} (h : TCVMA A P K V xs) (hd : TCVA A P V d)
      (hok : storedOk K k (map_keys xs) = true ∧ erase t = erase V) :
      TCVA A P (.MapType K V) (.MapV k t xs d)
  | refine {x : Id} {T : Ty} {p : Expr} {v : Value} (h : TCVA A P T v) :
      TCVA A P (.RefinementType x T p) v
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vs : List Binding}
      (GT : List (Id × List Ty × List Ty × Ty)) (hGT : GTOk P GT) (σ : List (Id × Ty))
      (Γ : List (Id × Ty)) {U : Ty}
      (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
      (hbd : CtxBound Γ vs (.Lambda ps b))
      (hval : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCVA A P (erase T) a)
      (hag : TyAgree σ tys)
      [hadm : Asked (A.clo (.FunctionType
        (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) (erase U))
        (.ClosureV ps b (.Env tys vs)))] :
      TCVA A P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U))
        (.ClosureV ps b (.Env tys vs))
/-- `TCVA` position by position. -/
inductive TCVLA (A : Ask) (P : Program) : List Ty → List Value → Prop where
  | nil : TCVLA A P [] []
  | cons {T : Ty} {Ts : List Ty} {a : Value} {as : List Value} (h : TCVA A P T a)
      (t : TCVLA A P Ts as) : TCVLA A P (T :: Ts) (a :: as)
/-- Elements of sets of `TCVA` at `T`. -/
inductive TCVEA (A : Ask) (P : Program) : Ty → List Value → Prop where
  | nil {T : Ty} : TCVEA A P T []
  | cons {T : Ty} {a : Value} {as : List Value} (h : TCVA A P T a) (t : TCVEA A P T as) :
      TCVEA A P T (a :: as)
/-- Entries of bags of `TCVA` at `T`. -/
inductive TCVBA (A : Ask) (P : Program) : Ty → List BagEntry → Prop where
  | nil {T : Ty} : TCVBA A P T []
  | cons {T : Ty} {a : Value} {k : Int} {as : List BagEntry} (h : TCVA A P T a)
      (t : TCVBA A P T as) [hk : Asked (A.bags → 0 < k)] : TCVBA A P T (.BagEntry a k :: as)
/-- Entries of maps of `TCVA` keys at `K` and values at `V`. -/
inductive TCVMA (A : Ask) (P : Program) : Ty → Ty → List MapEntry → Prop where
  | nil {K V : Ty} : TCVMA A P K V []
  | cons {K V : Ty} {a c : Value} {as : List MapEntry} (h : TCVA A P K a) (hv : TCVA A P V c)
      (t : TCVMA A P K V as) : TCVMA A P K V (.MapEntry a c :: as)
end

/-- Values of type-checked closures, whatever the oracle. -/
abbrev TCV (_O : Oracle) (P : Program) : Ty → Value → Prop := TCVA .none P
/-- `TCV` position by position. -/
abbrev TCVL (_O : Oracle) (P : Program) : List Ty → List Value → Prop := TCVLA .none P
/-- Elements of sets of `TCV`. -/
abbrev TCVE (_O : Oracle) (P : Program) : Ty → List Value → Prop := TCVEA .none P
/-- Entries of bags of `TCV`. -/
abbrev TCVB (_O : Oracle) (P : Program) : Ty → List BagEntry → Prop := TCVBA .none P
/-- Entries of maps of `TCV`. -/
abbrev TCVM (_O : Oracle) (P : Program) : Ty → Ty → List MapEntry → Prop := TCVMA .none P

/-- Values of type-checked closures that the semantics admits. -/
abbrev TCAd (O : Oracle) (P : Program) : Ty → Value → Prop := TCVA (.admitted O P) P

section
variable {A A' : Ask} {P : Program}

mutual
/-- Values keep what asks for less, or for the same of closures. -/
theorem tcva_mono (hc : ∀ T v, A.clo T v → A'.clo T v) (hb : A'.bags → A.bags) :
    ∀ {T : Ty} {v : Value}, TCVA A P T v → TCVA A' P T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvla_mono hc hb h)
  | _, _, .adt hF h heq hta => .adt hF (tcvla_mono hc hb h) heq hta
  | _, _, .prop Γ hfv hbd hval => .prop Γ hfv hbd fun x T a hx ha => tcva_mono hc hb (hval x T a hx ha)
  | _, _, .set h hok => .set (tcvea_mono hc hb h) hok
  | _, _, .bag (hc := h1) h ht => .bag (hc := ⟨fun h2 => h1.out (hb h2)⟩) (tcvba_mono hc hb h) ht
  | _, _, .map h hd hok => .map (tcvma_mono hc hb h) (tcva_mono hc hb hd) hok
  | _, _, .refine h => .refine (tcva_mono hc hb h)
  | _, _, .clo (hadm := _) GT hGT σ Γ hb' hbd hval hag => .clo (hadm := ⟨hc _ _ (Asked.out (p := A.clo _ _))⟩) GT hGT σ Γ hb' hbd
      (fun x T a hx ha => tcva_mono hc hb (hval x T a hx ha)) hag
theorem tcvla_mono (hc : ∀ T v, A.clo T v → A'.clo T v) (hb : A'.bags → A.bags) :
    ∀ {Ts : List Ty} {xs : List Value}, TCVLA A P Ts xs → TCVLA A' P Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_mono hc hb h) (tcvla_mono hc hb t)
theorem tcvea_mono (hc : ∀ T v, A.clo T v → A'.clo T v) (hb : A'.bags → A.bags) :
    ∀ {T : Ty} {xs : List Value}, TCVEA A P T xs → TCVEA A' P T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_mono hc hb h) (tcvea_mono hc hb t)
theorem tcvba_mono (hc : ∀ T v, A.clo T v → A'.clo T v) (hb : A'.bags → A.bags) :
    ∀ {T : Ty} {xs : List BagEntry}, TCVBA A P T xs → TCVBA A' P T xs
  | _, _, .nil => .nil
  | _, _, .cons (hk := hk) h t => .cons (hk := ⟨fun h2 => hk.out (hb h2)⟩) (tcva_mono hc hb h) (tcvba_mono hc hb t)
theorem tcvma_mono (hc : ∀ T v, A.clo T v → A'.clo T v) (hb : A'.bags → A.bags) :
    ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A P K V xs → TCVMA A' P K V xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcva_mono hc hb h) (tcva_mono hc hb hv) (tcvma_mono hc hb t)
end

/-- What is asked beyond the types can be forgotten. -/
theorem TCVA.weak {O : Oracle} {T : Ty} {v : Value} (h : TCVA A P T v) : TCV O P T v :=
  tcva_mono (fun _ _ _ => trivial) False.elim h

theorem TCVLA.weak {O : Oracle} {Ts : List Ty} {xs : List Value} (h : TCVLA A P Ts xs) :
    TCVL O P Ts xs := tcvla_mono (fun _ _ _ => trivial) False.elim h

end

/-- The typed relation lets closures be related by their bodies and environments. -/
class Syn (l : Leaf) : Prop where
  out : ∀ L, l = some L → L.syn

instance : Syn none := ⟨fun _ h => by cases h⟩

theorem LeafOk.syn {Ws : Oracle → Prop} (h : LeafOk Ws P l) : Syn l := ⟨fun L hL => (h L hL).1⟩

section
mutual
/-- Values of type-checked closures are related to themselves, whatever the leaf relation, if it
lets closures be related by their bodies and environments. -/
theorem tcv_tr [hl : Syn l] : ∀ {T : Ty} {v : Value}, TCV O P T v → TRq Ws P l T v v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvl_tr h)
  | _, _, .adt hF h heq hta => .adt hF (tcvl_tr h) heq hta
  | _, _, .prop Γ hfv hbd hval => .prop (hsd := ⟨fun L h => ⟨hl.out L h, hbd, hbd⟩⟩) Γ hfv (fun _ _ _ _ ha => by simp [ha])
      (fun x T a a' hx ha ha' => by rw [ha] at ha'; cases ha'; exact tcv_tr (hval x T a hx ha))
      (fun _ _ _ h => h)
  | _, _, .set h hok => .set (tcve_tr h) ⟨hok, hok⟩
  | _, _, .bag h ht => .bag (hsd := ⟨fun _ _ => ht⟩) (tcvb_tr h)
  | _, _, .map h hd hok => .map (tcvm_tr h) (tcv_tr hd) ⟨hok.1, hok.1, hok.2⟩
  | _, _, .refine h => .refine (tcv_tr h)
  | _, _, .clo GT hGT σ Γ hb hbd hval hag => .clo (hsd := ⟨fun L h => ⟨hl.out L h, hbd, hbd⟩⟩) GT hGT σ Γ hb (fun _ _ _ _ ha => by simp [ha])
      (fun x T a a' hx ha ha' => by rw [ha] at ha'; cases ha'; exact tcv_tr (hval x T a hx ha))
      (fun _ _ _ h => h) hag
theorem tcvl_tr [hl : Syn l] : ∀ {Ts : List Ty} {xs : List Value}, TCVL O P Ts xs → TRLq Ws P l Ts xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcvl_tr t)
theorem tcve_tr [hl : Syn l] : ∀ {T : Ty} {xs : List Value}, TCVE O P T xs → TREq Ws P l T xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcve_tr t)
theorem tcvb_tr [hl : Syn l] : ∀ {T : Ty} {xs : List BagEntry}, TCVB O P T xs → TRBq Ws P l T xs xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcv_tr h) (tcvb_tr t)
theorem tcvm_tr [hl : Syn l] : ∀ {K V : Ty} {xs : List MapEntry}, TCVM O P K V xs → TRMq Ws P l K V xs xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcv_tr h) (tcv_tr hv) (tcvm_tr t)
end

end

/-! ## Values of type-checked closures, whatever the oracle -/

section
variable {O O' : Oracle} {P : Program}

/-- `TCV` doesn't read the oracle. -/
theorem tcv_oracle {T : Ty} {v : Value} (h : TCV O P T v) : TCV O' P T v := h
theorem tcvl_oracle {Ts : List Ty} {xs : List Value} (h : TCVL O P Ts xs) : TCVL O' P Ts xs := h
theorem tcve_oracle {T : Ty} {xs : List Value} (h : TCVE O P T xs) : TCVE O' P T xs := h
theorem tcvb_oracle {T : Ty} {xs : List BagEntry} (h : TCVB O P T xs) : TCVB O' P T xs := h
theorem tcvm_oracle {K V : Ty} {xs : List MapEntry} (h : TCVM O P K V xs) : TCVM O' P K V xs := h

set_option smartUnfolding false in
/-- The closures that an oracle admits don't depend on its answers. -/
theorem admitted_withAnswers (O : Oracle) (qa : Question → Bool) :
    admitted (O.withAnswers qa) = admitted O := by
  with_unfolding_all rfl

theorem ask_withAnswers (O : Oracle) (qa : Question → Bool) :
    Ask.admitted (O.withAnswers qa) P = Ask.admitted O P := by
  simp only [Ask.admitted, admitted_withAnswers]

/-- Variables of `Γ` with values of `TCV` at their erased types relate their environment to
itself. -/
theorem tenv_of_tcv {Γ : List (Id × Ty)} {vs : List Binding}
    (h : ∀ x T a, ibVarTy Γ x = some T → lookup_var vs x = .Ok a → TCV O P (erase T) a) :
    TEnv Ws P Γ vs vs :=
  ⟨fun _ _ _ _ ha => by simp [ha],
    fun x T a a' hx ha ha' => by
      rw [ha] at ha'; cases ha'; exact tcv_tr (h x T a hx ha),
    fun _ _ _ h => h⟩

end

end Inox.Joined
