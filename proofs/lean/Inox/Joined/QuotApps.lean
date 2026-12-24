/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.FirstOrder
public import Inox.Joined.LinkCodes
public import Inox.Joined.QuotFacts
public import Inox.Joined.RepTyped
public import Inox.Lowered.QuotientApps
public import Inox.Quotient.Congruent
public import Inox.Quotient.ConstructedTypes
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
# The dispatchers of the query of an input with quotients

The graph of the query answers the dispatchers of the function values of an input with quotients
with the lowering of the results of the applications (`appsBy`). This is a function of the code and
of the lowerings of the arguments (`appsAgree_congruent`) where the source graph answers these
function values with their results, and they are congruent, as the solver assumes
(`QuotientAssumption`): function values of one code are of one class, and have the same results on
the same arguments, and a congruent function value has equal results on arguments of one lowering.

The dispatchers then answer with values of their types, and with the same one for the arguments that
are the same SMT value (`graphTy_apps`).

Limit: the arguments and the results are of types whose values the program compares, of the kinds of
`repKind`, and the results hold no sets nor maps, or are of
a first-order type (`FoTy`), which has no quotient.
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE Veq Shape Laws GLaws Alike CongruentFn SortsCmp TypedRep CmpArgs cmpT cmpA shapeT
  shapeA fieldShapes classGraph inList allCtors allCtors_ok fieldTysB)

/-! ## Values of one class -/

mutual
/-- The type is one of scalars, of an instance of `W`, or of tuples of such types: its values hold no
function value nor collection where the fields of the instances are of such types (`plainInst`). -/
def plainTyB (W : List (Id × List Ty)) : Ty → Bool
  | .TupleType ts => plainTysB W ts
  | .ADTType s tps => inList W s tps
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType | .BVType _ _
  | .FPType _ _ | .RoundingModeType | .TypeParameter _ => true
  | _ => false
def plainTysB (W : List (Id × List Ty)) : List Ty → Bool
  | [] => true
  | t :: ts => plainTyB W t && plainTysB W ts
end

theorem plainTysB_mem {W : List (Id × List Ty)} : ∀ {ts : List Ty}, plainTysB W ts = true →
    ∀ t ∈ ts, plainTyB W t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [plainTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact plainTysB_mem h.2 t ht

/-- The fields of the instance `p` are of the types of `plainTyB`. -/
def plainInst (P : Program) (W : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  allCtors P p.1 fun c => match fieldTysB P c p.2 with
    | some ts => plainTysB W ts
    | none => true

theorem plains_of_zip : ∀ {vs : List Value} {ts : List Ty}, vs.length = ts.length →
    (∀ p ∈ vs.zip ts, Plain p.1) → Plains vs
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ | _ :: _, [], h, _ => by simp at h
  | v :: vs, t :: ts, h, hp => ⟨hp (v, t) (.head _), plains_of_zip (by simpa using h) fun p hm => hp p (.tail _ hm)⟩

/-- The values of the types of `plainTyB` hold no function value nor collection. -/
theorem plain_of_hasE {O : Oracle} {P : Program} {W : List (Id × List Ty)}
    (hW : ∀ p ∈ W, plainInst P W p = true) {T : Ty} {v : Value} (h : HasE O P T v) :
    plainTyB W T = true → Plain v := by
  induction h with
  | @prim T v h => intro hT; cases T <;> cases v <;> trivial
  | generic => exact fun _ => trivial
  | tuple hl _ ih =>
    exact fun hT => plains_of_zip hl fun p hp => ih p hp (plainTysB_mem hT _ (List.of_mem_zip hp).2)
  | set | bag | map | clo | prop => intro hT; cases hT
  | adt hc hf hl _ _ ih =>
    intro hT
    have h := allCtors_ok (hW _ (Inox.Quotient.inList_mem hT)) hc
    simp only [Inox.Quotient.fieldTysB_eq, hf] at h
    exact plains_of_zip hl fun p hp => ih p hp (plainTysB_mem h _ (List.of_mem_zip hp).2)

/-- The results of the function value on values of the types `ts` are of the type `u`. -/
def FnTyped (O : Oracle) (P : Program) (ts : List Ty) (u : Ty) (w : Value) : Prop :=
  ∀ vs, vs.length = ts.length → (∀ p ∈ vs.zip ts, HasE O P p.2 p.1) →
    ∀ n r, fapply noGraph O P n w vs = .Ok r → HasE O P u r

/-- A function value of a function type has results of its type on values of the erased types of the
arguments, where these are types of data whose collections carry their types (`Stored`). -/
theorem fnTyped_of_type {O : Oracle} {P P0 : Program} (hO : O.Sound) (hTW : O.TypingWF P)
    (hT : O.TypingWF P0) {W : Id → List Ty → Bool} (hW : Inox.Quotient.DetFields O P W)
    (hI : Inox.Quotient.InvDet O P W) {ts : List Ty} {u : Ty} (hts : Inox.Quotient.detBs W ts = true)
    (hf : ∀ t ∈ ts, ∀ v, HasE O P t v → Inox.Quotient.Stored O P t v) (hu : Inox.Quotient.simpleT u = true) {w : Value}
    (hw : O.has_type P (.Env [] []) w (.FunctionType ts u) = true) : FnTyped O P ts u w := by
  intro vs hl hvs n r hr
  have ha : O.have_types P (.Env [] []) vs ts = true := hT.detC _ _
    (Inox.Quotient.det_types hT hl fun p m => Inox.Quotient.hasE_closed hT hO hW hI (hvs p m)
      (Inox.Quotient.detBs_mem hts _ (List.of_mem_zip (a := p.1) m).2)
      (hf _ (List.of_mem_zip (a := p.1) m).2 _ (hvs p m)))
  have hA := hTW.toAnswered
  have ht : O.has_type P (.Env [] []) r u = true := by
    have h := Inox.Truth.fapply_sound_guarded hO hTW hr
    rw [(hTW.so hO).has_type _ _ _ _ (by twf)] at hw
    cases w <;> simp only [Bool.and_eq_true, reduceCtorEq] at hw
    have hw := hw.1.2
    rw [(hTW.so hO).function_has_type _ _ _ _ _ (by twf)] at hw
    simp only [decide_eq_true_eq] at hw
    have hw := hw vs n r
    simp only [h, decide_true, Bool.not_true, Bool.false_or, ha, Bool.and_eq_true] at hw
    exact hw.2
  have h := Inox.Quotient.hasE_of_type hT hO _ _ (Nat.lt_succ_self _) _ _ _ (Nat.lt_succ_self _) ht
  rwa [show env_types (.Env [] []) = [] from rfl, Inox.QEquiv.resolveT_nil,
    Inox.Quotient.erase_simple _ hu] at h

/-! ## The applications of one code -/

section
variable {Gs : Graph} {O : Oracle} {Ps P PW : Program} {S : LSig} {C : Codes} {Cd : Vals} {CT : DCodes}
  {E E' E'' : Id → Bool} {D : Id → List Ty} {σ : Id → Id} {EC : Bool → Id → Bool}
  {cd : Ty → Value → Int} {ch : Value → Value} {A : Id → Option (List Ty)} {F : Value → Prop}

/-- What is needed of the function values `w` that the dispatcher of the type `T` takes the code `j`
for: `j` is their code at `T`, the source graph answers their applications, as one of `F`, and they
are congruent functions with results of their type. -/
structure FnAt [ByResults] (O : Oracle) (P : Program) (Rep : Id → List Ty → Value → Prop) (cd : Ty → Value → Int)
    (F : Value → Prop) (T : Ty) (ts : List Ty) (u : Ty) (j : Int) (w : Value) : Prop where
  ty : erase T = .FunctionType ts u
  code : TypedCodeOf O P cd T w j
  ans : F w
  congr : CongruentFn O P Rep (shapeA ts) (shapeT u) w
  typed : FnTyped O P ts u w

/-- `FnAt` of the function values that a dispatcher of a link takes a code for (`linkCT`), at the type of
the dispatcher. -/
theorem fnAt_link [ByResults] {R : InputRead} {L : Link} {Rep : Id → List Ty → Value → Prop} {g : Id} {ts : List Ty}
    {u : Ty} {j : Int} {w : Value} (hC : C.code = (codesT O R.program cd).code)
    (hj : TakesCode (linkCT O cd R L) C Cd g j w) (hT : erase (L.dTy R g) = .FunctionType ts u)
    (ht : CVal O R.program (.FunctionType ts u) w) (hF : F w)
    (hc : CongruentFn O R.program Rep (shapeA ts) (shapeT u) w) (hr : FnTyped O R.program ts u w) :
    FnAt O R.program Rep cd F (L.dTy R g) ts u j w := by
  obtain ⟨-, B, hB, hb⟩ := hj
  refine ⟨hT, ⟨codeOf_codesAt (B := B) ?_ hb, hT ▸ ht⟩, hF, hc, hr⟩
  simpa only [codesAt, hC] using hB

mutual
/-- The type of a kind whose equality is kept is one that the program compares, if those of the
datatypes are. -/
theorem cmpT_kindTy (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true) (k : LK)
    (hk : repKind E k = true) : cmpT EC false (Inox.Lowered.kindTy σ D k) = true := by
  cases k with
  | mset A e => exact cmpT_kindTy hcmp e hk
  | mmap A B k w =>
    simp only [repKind, Bool.and_eq_true] at hk
    simp only [Inox.Lowered.kindTy, cmpT, Bool.and_eq_true]
    exact ⟨cmpT_kindTy hcmp k hk.1, cmpT_kindTy hcmp w hk.2⟩
  | data s => exact hcmp _ hk
  | tuple ks => exact cmpA_kindTys hcmp ks hk
  | _ => simp [Inox.Lowered.kindTy, cmpT]
theorem cmpA_kindTys (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true) :
    ∀ ks : List LK, repKinds E ks = true → Inox.Quotient.cmpA EC false (Inox.Lowered.kindTys σ D ks) = true
  | [], _ => rfl
  | k :: ks, h => by
    simp only [repKinds, Inox.Lowered.kindTys, Inox.Quotient.cmpA, Bool.and_eq_true] at h ⊢
    exact ⟨cmpT_kindTy hcmp k h.1, cmpA_kindTys hcmp ks h.2⟩
end

theorem shapeA_get : ∀ {ts : List Ty} {i : Nat} {S : Shape}, (shapeA ts)[i]? = some S →
    ∃ t, ts[i]? = some t ∧ S = shapeT t
  | [], _, _, h => by simp [shapeA] at h
  | t :: _, 0, _, h => by simp only [shapeA, List.getElem?_cons_zero, Option.some.injEq] at h
                          exact ⟨t, rfl, h.symm⟩
  | _ :: ts, i + 1, _, h => by
    simp only [shapeA, List.getElem?_cons_succ] at h ⊢; exact shapeA_get h

/-- The graph of the input doesn't get stuck on a function value whose applications it answers with
their results. -/
theorem classGraph_not_stuck {w : Value} (hF : F w) {X : Asm} {n : Int} {vs : List Value} :
    fapplyA X (classGraph O Ps ch A F) O Ps n w vs ≠ .Stuck := by
  rw [Inox.Quotient.fapplyA_app (Inox.Quotient.resultApps_some hF)]
  split
  · simp
  · split <;> simp

/-- Arguments of the kinds of a dispatcher are of the types of these kinds, and good at their shapes. -/
theorem goodArgs (hQ : QuotKinds Ps S.kinds E D σ)
    (hKT : KindTys Ps S.kinds E D σ) (hd : ∀ v, Cd.data v ↔ TypedData O Ps S.kinds E v) (hcl : ∀ xs, Cd.coll xs)
    (hSC : SortsCmp EC Ps) (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true)
    {Eb : Id → Bool}
    (hB : BoolKinds O Ps S.kinds Cd E E'' Eb D σ (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps)) {ks : List LK}
    (k1b : ks.all (repKind Eb) = true) (g1 : ks.all (setTags σ D) = true) {xs : List Value}
    (h : Has S.kinds Cd (.tuple ks) (.TupleV xs)) :
    xs.length = (ks.map (Inox.Lowered.kindTy σ D)).length ∧
      (∀ p ∈ xs.zip (ks.map (Inox.Lowered.kindTy σ D)), HasE O Ps p.2 p.1) ∧
      ∀ (i : Nat) T a, (shapeA (ks.map (Inox.Lowered.kindTy σ D)))[i]? = some T → xs[i]? = some a →
        Inox.Quotient.Good O Ps (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps) T a := by
  have k1 : ks.all (repKind E) = true :=
    List.all_eq_true.mpr fun i hi => repKind_le hB.sub (List.all_eq_true.mp k1b i hi)
  have z := hasE_of_hass hQ hKT (fun v => (hd v).1) k1 g1 h
  refine ⟨by simpa using has_tuple_length h, z, fun i T a e1 e2 => ?_⟩
  obtain ⟨t, e4, rfl⟩ := shapeA_get e1
  obtain ⟨i0, hi, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? e4)
  have h := z (a, Inox.Lowered.kindTy σ D i0)
    (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, e2, e4]))
  have ki := List.all_eq_true.mp k1b _ hi
  refine ⟨?_, Inox.Quotient.pos_of_hasE hSC h (cmpT_kindTy hcmp _ (repKind_le hB.sub ki))⟩
  rw [Inox.Lowered.shapeT_kindTy (repKind_le hB.sub ki)]
  exact Inox.Quotient.hasS_of_boolRep (hB.shape ki
    (has_of_hasE hQ hKT (fun v => (hd v).2) hcl h rfl (repKind_le hB.sub ki) (List.all_eq_true.mp g1 _ hi)))

/-- **Function values of one code have results on the same arguments**: where one of them has a result
on arguments of the kinds of the dispatcher, so has the other, and the arguments are good at their shapes. -/
theorem app_same_code [ByResults] (off : ¬ByResults.on) [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps)
    (hD : ∀ {n w vs r}, apply O Ps true n w vs = .Ok r → ∃ m, fapply noGraph O Ps m w vs = .Ok r)
    (hQ : QuotKinds Ps S.kinds E D σ)
    (hKT : KindTys Ps S.kinds E D σ) (hd : ∀ v, Cd.data v ↔ TypedData O Ps S.kinds E v) (hcl : ∀ xs, Cd.coll xs)
    (hSC : SortsCmp EC Ps) (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true)
    {Eb : Id → Bool}
    (hB : BoolKinds O Ps S.kinds Cd E E'' Eb D σ (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps)) {ks : List LK}
    (k1b : ks.all (repKind Eb) = true) (g1 : ks.all (setTags σ D) = true)
    {N : Ty → Prop} (hN : FlatTys Ps N) (hNk : ∀ i ∈ ks, N (Inox.Lowered.kindTy σ D i))
    (hCC : ClassCodes O Ps cd) {T u : Ty} {j : Int} {w w' : Value}
    (hf : FnAt O Ps (TypedRep (CmpArgs EC) O Ps) cd F T (ks.map (Inox.Lowered.kindTy σ D)) u j w)
    (hf' : FnAt O Ps (TypedRep (CmpArgs EC) O Ps) cd F T (ks.map (Inox.Lowered.kindTy σ D)) u j w')
    {us : List Value} (hus : Has S.kinds Cd (.tuple ks) (.TupleV us)) {n : Int} {r : Value}
    (hr : fapply (classGraph O Ps ch A F) O Ps n w us = .Ok r) :
    (∀ (i : Nat) T a, (shapeA (ks.map (Inox.Lowered.kindTy σ D)))[i]? = some T → us[i]? = some a →
        Inox.Quotient.Good O Ps (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps) T a) ∧
      us.length = (ks.map (Inox.Lowered.kindTy σ D)).length ∧
      ∃ m v, fapply noGraph O Ps m w' us = .Ok v := by
  obtain ⟨l, z, gd⟩ := goodArgs hQ hKT hd hcl hSC hcmp hB k1b g1 hus
  refine ⟨gd, l, ?_⟩
  obtain ⟨-, m, hm⟩ := (Inox.Quotient.classGraph_applied hO hf.ans).1 hr
  have hs : SelfTs O Ps (ks.map (Inox.Lowered.kindTy σ D)) us := by
    have : TCVL O Ps (ks.map (Inox.Lowered.kindTy σ D)) us := tcvl_of_zip l fun p hp => by
      obtain ⟨i, hi, e⟩ := List.mem_map.mp (List.of_mem_zip (a := p.1) hp).2
      exact tcv_of_hasE hO hN (z p hp) (e ▸ hNk i hi)
    exact ⟨this, fun on => absurd on off⟩
  have hc := hf.code.csame hCC hf'.code
  rw [hf.ty] at hc
  obtain ⟨m3, u1, h3, -⟩ := (csame_apply_fun hO hTW hs hc).1 m r (Inox.Truth.fapply_sound_guarded hO hTW hm)
  obtain ⟨m4, h4⟩ := hD h3
  exact ⟨m4, u1, h4⟩

/-- **The applications of one code have results of one lowering**, where the codes are by classes,
and each function value of a code is a congruent one that the graph of the input answers with its
results. -/
theorem appsAgree_congruent [ByResults] (off : ¬ByResults.on) [KeepsAdmitted O Ps] (hO : O.Sound) (hTW : O.TypingWF Ps) (hQ : QuotKinds Ps S.kinds E D σ)
    (hKT : KindTys Ps S.kinds E D σ) (hd : ∀ v, Cd.data v ↔ TypedData O Ps S.kinds E v) (hcl : ∀ xs, Cd.coll xs)
    (hSC : SortsCmp EC Ps) (hcmp : ∀ s, E s = true → cmpT EC false (.ADTType (σ s) (D s)) = true)
    (hL : GLaws O Ps (TypedRep (CmpArgs EC) O Ps))
    (hS : RepKinds O Ps S.kinds Cd E D σ (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps)) {Eb : Id → Bool}
    (hB : BoolKinds O Ps S.kinds Cd E E'' Eb D σ (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps))
    (hT : KindsFn S.kinds)
    (hK : ∀ c tps s ks, S.kinds c tps = some (s, ks) → E s = true → ∃ c', S.ctors c tps = some c')
    (hI : ∀ c tps d tps' c', S.ctors c tps = some c' → S.ctors d tps' = some c' → c = d)
    {M : LK → Value → Prop} {H : LK → Prop} (hM : LowersTo S.cmap Cd C CT E M H)
    (hH : ∀ g ks k, S.apps g = some (ks, k) → H k)
    (hrep : C.rep = chosenRep O Ps (fieldShapes Ps) (TypedRep (CmpArgs EC) O Ps))
    (hR : Inox.Lowered.RepsOk O Ps P S.kinds Cd C.rep)
    (hq : KeepsEq O Ps P S.kinds Cd S.cmap C CT E' E'')
    {Dead : Id → Prop} (hDead : ∀ g j w, Dead g → ¬ TakesCode CT C Cd g j w)
    (hk : ∀ g ks k, S.apps g = some (ks, k) → ¬ Dead g → ks.all (repKind Eb) = true ∧ repKind Eb k = true)
    (hm : ∀ g ks k, S.apps g = some (ks, k) → ¬ Dead g → ks.all (keysIn E') = true ∧ keysIn E' k = true)
    (hkt : ∀ g ks k, S.apps g = some (ks, k) → ¬ Dead g → ks.all (setTags σ D) = true ∧ setTags σ D k = true)
    {N : Ty → Prop} (hN : FlatTys Ps N)
    (hPl : ∀ g ks k, S.apps g = some (ks, k) → (∀ v, HasE O Ps (Inox.Lowered.kindTy σ D k) v → Plain v) ∨
      FoTy Ps (Inox.Lowered.kindTy σ D k) ∧ N (Inox.Lowered.kindTy σ D k))
    (hNk : ∀ g ks k, S.apps g = some (ks, k) → ¬ Dead g → ∀ i ∈ ks, N (Inox.Lowered.kindTy σ D i))
    (hCC : ClassCodes O Ps cd) {T : Id → Ty}
    (hw : ∀ g ks k, S.apps g = some (ks, k) → ∀ j w, TakesCode CT C Cd g j w →
      FnAt O Ps (TypedRep (CmpArgs EC) O Ps) cd F (T g) (ks.map (Inox.Lowered.kindTy σ D))
        (Inox.Lowered.kindTy σ D k) j w) :
    AppsAgree (classGraph O Ps ch A F) O Ps S C Cd CT M := by
  classical
  -- the dispatchers that take no codes agree trivially: the others are those of a signature without them
  intro g0 ks0 k0 hg0 j0 w0 w0' hw0
  by_cases hd0 : Dead g0
  · exact (hDead g0 j0 w0 hd0 hw0).elim
  let S' : LSig := { S with apps := fun g => if Dead g then none else S.apps g }
  have hS' : ∀ {g ks k}, S'.apps g = some (ks, k) → S.apps g = some (ks, k) ∧ ¬ Dead g := fun {g ks k} h => by
    by_cases hd : Dead g
    · simp [S', hd] at h
    · simp only [S', hd, ite_false] at h
      exact ⟨h, hd⟩
  have hg0' : S'.apps g0 = some (ks0, k0) := by simp only [S', hd0, ite_false]; exact hg0
  refine appsAgree_of_equal (S := S') hO hQ hS hL hB hT hK hI hM (fun g ks k hg => hH g ks k (hS' hg).1) hrep hR hq
    (fun g ks k hg => hk g ks k (hS' hg).1 (hS' hg).2) (fun g ks k hg => hm g ks k (hS' hg).1 (hS' hg).2)
    (fun {g ks k} hg {j w w'} hj hj' {vs us} hvs hus hv {n r} hr => ?_) hg0' hw0
  obtain ⟨hg, hdg⟩ := hS' hg
  obtain ⟨k1b, k2b⟩ := hk g ks k hg hdg
  have k2 := repKind_le hB.sub k2b
  obtain ⟨g1, g2⟩ := hkt g ks k hg hdg
  have hf := hw g ks k hg j w hj
  have hf' := hw g ks k hg j w' hj'
  have hhas : ∀ {u}, HasE O Ps (Inox.Lowered.kindTy σ D k) u → Has S.kinds Cd k u := fun h =>
    has_of_hasE hQ hKT (fun v => (hd v).2) hcl h rfl k2 g2
  obtain ⟨l1, z1, gd1⟩ := goodArgs hQ hKT hd hcl hSC hcmp hB k1b g1 hvs
  obtain ⟨l2, z2, gd2⟩ := goodArgs hQ hKT hd hcl hSC hcmp hB k1b g1 hus
  obtain ⟨-, m, hm⟩ := (Inox.Quotient.classGraph_applied hO hf.ans).1 hr
  have tr := hf.typed vs l1 z1 m r hm
  refine ⟨hhas tr, fun m' => ⟨classGraph_not_stuck hf'.ans, fun u hu => ?_⟩⟩
  obtain ⟨-, m1, hu⟩ := (Inox.Quotient.classGraph_applied hO hf'.ans).1 hu
  have tu0 := hf'.typed us l2 z2 m1 u hu
  have tu := hhas tu0
  -- the function value has equal results on the arguments
  obtain ⟨m2, u0, h1, h2⟩ := hf.congr vs us (by rw [Inox.Quotient.shapeA_length, l1])
    (by rw [Inox.Quotient.shapeA_length, l2]) (fun i U a b e1 e2 e3 => by
      refine ⟨gd1 i U a e1 e2, gd2 i U b e1 e3, ?_⟩
      have := List.forall₂_iff_get.mp hv
      obtain ⟨p1, rfl⟩ := List.getElem?_eq_some_iff.mp e2
      obtain ⟨p2, rfl⟩ := List.getElem?_eq_some_iff.mp e3
      exact this.2 i p1 p2) m r hm
  -- the function values of one code have the same results
  have hs : SelfTs O Ps (ks.map (Inox.Lowered.kindTy σ D)) us := by
    have : TCVL O Ps (ks.map (Inox.Lowered.kindTy σ D)) us := tcvl_of_zip l2 fun p hp => by
      obtain ⟨i, hi, e⟩ := List.mem_map.mp (List.of_mem_zip (a := p.1) hp).2
      exact tcv_of_hasE hO hN (z2 p hp) (e ▸ hNk g ks k hg hdg i hi)
    exact ⟨this, fun on => absurd on off⟩
  have hc := hf.code.csame hCC hf'.code
  rw [hf.ty] at hc
  obtain ⟨m3, u1, h3, h4⟩ := (csame_apply_fun hO hTW hs hc).1 m2 u0
    (Inox.Truth.fapply_sound_guarded hO hTW h1)
  cases Inox.Bridge.apply_ok_unique hO h3 (Inox.Truth.fapply_sound_guarded hO hTW hu)
  refine ⟨tu, ?_⟩
  rcases hPl g ks k hg with hp | hfo
  · cases csame_plain h4 (.inr (hp u tu0))
    exact h2.2.2
  · -- results of a first-order type of one class have one normal form, as the equal ones have
    have vr := tcv_valTy (tcv_of_hasE hO hN tr hfo.2)
    have vu1 := tcv_valTy (csame_val h4).1.1
    have vu := tcv_valTy (tcv_of_hasE hO hN tu0 hfo.2)
    obtain ⟨m4, h5⟩ := h2.2.2
    have h5 : O.value_eq Ps m4 r u0 = .Ok true := h5 m4 (Int.le_refl _)
    rw [value_eq_canonD hO.toSoundRest hfo.1 vr vu1] at h5
    have e : canonD r = canonD u := by
      simpa only [Result.Ok.injEq, decide_eq_true_eq, csame_fo hfo.1 h4] using h5
    exact ⟨0, fun m _ => by
      show O.value_eq Ps m r u = _
      rw [value_eq_canonD hO.toSoundRest hfo.1 vr vu, e]
      simp⟩

/-- A graph that answers the dispatchers with the results of the applications (`appBy`) answers them as
the input and the semantics apply the function values, where the applications of one code agree and
the source graph answers the function values with their results. The evaluator has the results that
the semantics has (`hD`, `fapply_of_apply`). -/
theorem appsOk_by {G : Graph} (hO : O.Sound)
    (hD : ∀ {n w vs r}, apply O Ps true n w vs = .Ok r → ∃ m, fapply noGraph O Ps m w vs = .Ok r)
    {M : LK → Value → Prop} (hA : AppsAgree (classGraph O Ps ch A F) O Ps S C Cd CT M)
    (hG : ∀ g ks k, S.apps g = some (ks, k) →
      G g = some (appBy (classGraph O Ps ch A F) O Ps S C Cd CT M g ks k))
    (hF : ∀ g w, Cd g w → F w) : AppsOk (classGraph O Ps ch A F) G O Ps S C Cd CT where
  ok := appsBy_apps hA hG
  stuck := appsBy_stuck hA hG
  sem g ks k hg w hw j B hj hB vs vs' hvs hv _ r hr :=
    appsBy_apps hA hG g ks k hg w hw j B hj hB vs vs' hvs hv 1 r
      ((Inox.Quotient.classGraph_applied hO (hF g w hw)).2 ⟨by decide, hD hr⟩)

/-- The graph of the input answers the applications of closures only, and unfolds the lambdas that the
lowering reduces, where `F` holds of closures and of none of these lambdas. -/
theorem applies_classGraph (hF : ∀ v, F v → ∃ ps b e, v = .ClosureV ps b e)
    (hB : ∀ ps b e, S.betas (.Lambda ps b) = true → ¬ F (.ClosureV ps b e)) :
    S.Applies (classGraph O Ps ch A F) where
  clo v h := hF v (by
    by_contra hv
    exact h (by simp [classGraph, Inox.Quotient.resultApps, hv]))
  beta ps b e h := by simp [classGraph, Inox.Quotient.resultApps, hB ps b e h]

end

/-! ## The types of the answers -/

section
variable [FunTyping] {D : List Data} {Gs : Graph} {O : Oracle} {Ps P : Program} {L : LSig} {K : CMap}
  {C : Codes} {CT : DCodes} {Cd : Vals} {E E' E'' : Id → Bool} {σ nm : Id → Id} {T : Id → List Ty}
  {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop} {S : List Id}

/-- The lists that are lowered to `ys'` are lowered to `xs'`, where both are of types without function
values and the same SMT values, and each is what some list is lowered to. -/
theorem ClassHyps.vks_move (H : ClassHyps O Ps P Cd K C CT E E' E'' T σ nm F Rep D S) :
    ∀ {ks : List LK} {xs ys zs xs' ys' : List Value} {Us : List Ty}, ks.all (keysIn E') = true →
      ks.all (repKind (comparedSorts E E'')) = true → Has K.kinds Cd (.tuple ks) (.TupleV xs) →
        Has K.kinds Cd (.tuple ks) (.TupleV ys) →
        Has K.kinds Cd (.tuple ks) (.TupleV zs) → VKs K C ks xs xs' CT → VKs K C ks ys ys' CT →
          List.Forall₂ (HasV D) xs' Us → List.Forall₂ (HasV D) ys' Us → (∀ U ∈ Us, qArg S U = true) →
            xs'.map (trV D) = ys'.map (trV D) → VKs K C ks zs ys' CT → VKs K C ks zs xs' CT
  | [], _, _, _, xs', ys', _, _, _, .tupleNil, .tupleNil, .tupleNil, hx, hy, _, _, _, _, _ => by
    cases xs' with
    | nil => trivial
    | cons => exact hx.elim
  | k :: ks, _, _, _, xs', ys', _, hm, hk, .tupleCons a as, .tupleCons b bs, .tupleCons c cs, hx, hy, tx,
      ty, hU, he, hz => by
    simp only [List.all_cons, Bool.and_eq_true] at hm hk
    match xs', ys', hx, hy, tx, ty, he, hz with
    | x' :: xs', y' :: ys', hx, hy, .cons t1 ts1, .cons t2 ts2, he, hz =>
      simp only [List.map_cons, List.cons.injEq] at he
      have h1 := (H.veq_iff hm.1 hk.1 a b hx.1 hy.1 (hU _ (.head _)) t1 t2).2 he.1
      have h2 := (H.veq_low hm.1 hk.1 b c hy.1).2 hz.1
      have hs := fun {v} (h : Has K.kinds Cd k v) => H.bools hk.1 h
      exact ⟨(H.veq_low hm.1 hk.1 a c hx.1).1
          (Inox.Quotient.veq_trans H.sound H.laws.bool (hs a) (hs b) (hs c) h1 h2),
        H.vks_move hm.2 hk.2 as bs cs hx.2 hy.2 ts1 ts2 (fun U h => hU U (.tail _ h)) he.2 hz.2⟩

/-- A dispatcher that takes no codes answers nothing, so with values of its type. -/
theorem graphTy_dead {G : Graph} {g : Sig} {ks : List LK} {k : LK} {N : LK → Value → Prop}
    (hd : ∀ j w, ¬ TakesCode CT C Cd g.name j w)
    (hG : G g.name = some (appBy Gs O Ps L C Cd CT N g.name ks k)) : GraphTy G D g := by
  refine ⟨_, hG, fun vs v _ h => ?_⟩
  obtain ⟨-, j, -, -, -, ⟨w, -, -, hw, -⟩, -⟩ := appBy_some h
  exact (hd j w hw).elim

/-- A dispatcher of arguments of types without function values answers with values of its type, and with
the same one for arguments that are the same SMT value. -/
theorem graphTy_apps {G : Graph}
    (H : ClassHyps O Ps P Cd L.cmap C CT E E' E'' T σ nm F Rep D S) {g : Sig} {ks : List LK} {k : LK}
    (hkm : ks.all (keysIn E') = true) (hks : ks.all (repKind (comparedSorts E E'')) = true)
    (hG : G g.name = some (appBy Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k))
    (hret : g.ret = kindLowTy nm k) (hp : ∀ p ∈ g.params, qArg S p.2 = true) : GraphTy G D g := by
  refine ⟨_, hG, fun vs v hvs h => ?_⟩
  obtain ⟨hn, j, vs', r, rfl, ⟨w, us, n, hw, hus, hu, hr⟩, hv⟩ := appBy_some h
  refine ⟨hret ▸ hn, fun ws v' hws ht h' => ?_⟩
  obtain ⟨-, j', ws', r', rfl, ⟨w', us', n', hw', hus', hu', hr'⟩, -⟩ := appBy_some h'
  generalize g.params = ps at hp hvs hws
  obtain ⟨⟨y, U⟩, ps, rfl⟩ : ∃ p ps', ps = p :: ps' := by
    cases ps with
    | nil => cases hvs
    | cons p ps => exact ⟨p, ps, rfl⟩
  cases hvs with
  | cons _ ts1 => cases hws with
    | cons _ ts2 =>
  simp only [List.map_cons, List.cons.injEq] at ht
  obtain rfl : j = j' := by
    have := ht.1
    simp only [trV] at this
    injection this
  have hq : ∀ U ∈ ps.map Prod.snd, qArg S U = true := fun U h => by
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp h
    exact hp p (.tail _ hm)
  have e : AppAt Gs O Ps L C Cd CT g.name ks j vs' = AppAt Gs O Ps L C Cd CT g.name ks j ws' :=
    funext fun r => propext ⟨fun ⟨w, zs, n, h1, h2, h3, h4⟩ =>
        ⟨w, zs, n, h1, h2, H.vks_move hkm hks hus' hus h2 hu' hu ts2 ts1 hq ht.2.symm h3, h4⟩,
      fun ⟨w, zs, n, h1, h2, h3, h4⟩ =>
        ⟨w, zs, n, h1, h2, H.vks_move hkm hks hus hus' h2 hu hu' ts1 ts2 hq ht.2 h3, h4⟩⟩
  have e2 : appBy Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k (.IntV j :: vs') =
      appBy Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k (.IntV j :: ws') := by
    have e3 : AppTo Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k j vs' =
        AppTo Gs O Ps L C Cd CT (LowTyped D nm) g.name ks k j ws' := by
      funext u; simp only [AppTo, e]
    simp only [appBy, e3]
  rw [h, h'] at e2
  cases e2
  rfl

end

end Inox.Joined
