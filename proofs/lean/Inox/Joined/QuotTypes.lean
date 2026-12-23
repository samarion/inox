/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.QuotModel
import Inox.Quotient.ConstructedTypes

/-!
# The types of the inputs with quotients, by computed checks

What `quot_model` asks of the types of an input with quotients follows from checks of the instances
of its datatypes (`quotTypesCheck`): the values whose equality the program compares are of sorts
that hold no function (`cmpSorts`), and the instances that the link lowers have no invariant and
fields of flat types that are instances of the list too (`flatInst`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered Inox.QEquiv
open Inox.Quotient (allCtors_ok HasE HasQuotients QuotientAssumption SortsCmp cmpT cmpA ctors sorts ctorSort
  fieldTys fieldTysB allCtors ctorId simpleT simpleA detB detBs DetSorts inList fieldShapes Stored)

/-! ## The sorts whose values are compared -/

/-- The fields of the constructor `c` hold no function, by the sorts of `E`, in `n` rounds of
removing the sorts whose fields may hold some. With `b`, those of representations of quotients
count too. -/
def cmpRound (P : Program) (E : Id → Bool) (b : Bool) : Nat → List Id → List Id
  | 0, S => S
  | n + 1, S =>
    let S' := S.filter fun s => allCtors P s fun c => (!b && (sort_equality P c).isSome) ||
      match lookup_ctor (ctors P) c with
      | .Ok (.Constructor _ _ fs) =>
        cmpA (fun b' s => if b' then (if b then S.contains s else E s) else S.contains s) b
          (param_types fs)
      | _ => true
    if S'.length == S.length then S else cmpRound P E b n S'

/-- The names of the sorts of a program. -/
def sortNames (P : Program) : List Id := (sorts P).map fun | .Sort s _ _ _ => s

/-- The sorts of a program whose values hold no function, in representations of quotients either
(`true`), or but for these (`false`). -/
def cmpDecls (P : Program) : Inox.Quotient.Decls :=
  let S := sortNames P
  let S1 := cmpRound P (fun _ => false) true (S.length + 1) S
  { cmp := cmpRound P S1.contains false (S.length + 1) S, cmpS := S1, sigs := [], claws := []
    cons := [], ints := [], reps := [], data := [], ans := [] }

/-- The sorts of a program whose values are compared (`SortsCmp`), as `cmpDecls` computes them. -/
def cmpSorts (P : Program) : Bool → Id → Bool := (cmpDecls P).E

/-- The check that `cmpSorts` are comparable. -/
def cmpSortsB (P : Program) : Bool :=
  let dc := cmpDecls P
  dc.cmpS.all (dc.cmp.contains ·) && (ctors P).all fun k => dc.ctorOk P (ctorId k)

theorem sortsCmp_cmpSorts {P : Program} (h : cmpSortsB P = true) : SortsCmp (cmpSorts P) P := by
  simp only [cmpSortsB, Bool.and_eq_true, List.all_eq_true] at h
  exact Inox.Quotient.sortsCmp_ok h.1 h.2

/-! ## Flat instances -/

mutual
/-- The type holds no collection, and its widths, formats and arities are those of values. -/
def flatTyB (ss : List ADTSort) : Ty → Bool
  | .TupleType ts => flatTysB ss ts
  | .SetType _ | .BagType _ | .MapType _ _ => false
  | T => HasTyOk ss T
def flatTysB (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | t :: ts => flatTyB ss t && flatTysB ss ts
end

theorem flatTysB_mem {ss : List ADTSort} : ∀ {ts : List Ty}, flatTysB ss ts = true →
    ∀ t ∈ ts, flatTyB ss t = true
  | [], _, _, h => by cases h
  | u :: ts, h, t, ht => by
    simp only [flatTysB, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact flatTysB_mem h.2 t ht

mutual
theorem flatTyB_ok {ss : List ADTSort} : ∀ {T : Ty}, flatTyB ss T = true → HasTyOk ss T = true
  | .TupleType ts, h => by
    simp only [flatTyB] at h; simp only [HasTyOk]; exact flatTysB_ok h
  | .SetType _, h | .BagType _, h | .MapType _ _, h => by simp [flatTyB] at h
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h | .TypeParameter _, h
  | .ADTType _ _, h | .FunctionType _ _, h | .RefinementType _ _ _, h | .PiType _ _, h
  | .SigmaType _ _, h | .PropType, h => by simpa only [flatTyB] using h
theorem flatTysB_ok {ss : List ADTSort} : ∀ {ts : List Ty}, flatTysB ss ts = true →
    HasTysOk ss ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [flatTysB, Bool.and_eq_true] at h
    simp only [HasTysOk, flatTyB_ok h.1, flatTysB_ok h.2, Bool.and_self]
end

/-- The sort `p.1` at the type arguments `p.2` has no invariant, and constructors whose fields are of
flat types, whose sorts are instances of `W`. -/
def flatInst (P : Program) (W : List (Id × List Ty)) (p : Id × List Ty) : Bool :=
  ({ cmpDecls P with det := W } : Inox.Quotient.Decls).detOk P p &&
    allCtors P p.1 fun c => match fieldTysB P c p.2 with
      | some ts => flatTysB (pSs P) ts
      | none => true

/-- The types of the values of the instances `W`. -/
def InstTy (P : Program) (W : List (Id × List Ty)) (T : Ty) : Prop :=
  detB (inList W) T = true ∧ flatTyB (pSs P) T = true

/-- The type is a flat one of the instances `W`, or one of sets or maps of such types. -/
def collTyB (P : Program) (W : List (Id × List Ty)) : Ty → Bool
  | .SetType A => collTyB P W A
  | .MapType A B => collTyB P W A && collTyB P W B
  | T => detB (inList W) T && flatTyB (pSs P) T

theorem collTyB_flat {P : Program} {W : List (Id × List Ty)} {T : Ty} (h : InstTy P W T) :
    collTyB P W T = true := by
  obtain ⟨h1, h2⟩ := h
  cases T <;> first
    | (simp [flatTyB] at h2; done)
    | (simp only [collTyB, h1, h2, Bool.and_self])

section
variable {P : Program} {W : List (Id × List Ty)} (hW : ∀ p ∈ W, flatInst P W p = true)
include hW

theorem detSorts_flat : DetSorts P (inList W) :=
  Inox.Quotient.detSorts_ok (dc := { cmpDecls P with det := W })
    fun p hp => (Bool.and_eq_true_iff.mp (hW p hp)).1

/-- The fields of an instance of `W` are of flat types. -/
theorem flat_fields {s c : Id} {θ ts : List Ty} (hs : inList W s θ = true)
    (hc : ctorSort P c = some s) (hf : fieldTys P c θ = some ts) :
    ∀ t ∈ ts, InstTy P W t := by
  have h := allCtors_ok (Bool.and_eq_true_iff.mp (hW _ (Inox.Quotient.inList_mem hs))).2 hc
  simp only [Inox.Quotient.fieldTysB_eq, hf] at h
  obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hc
  have hd := (detSorts_flat hW s θ c k fs hs hk).2.2 ts hf
  exact fun t ht => ⟨Inox.Quotient.detBs_mem hd t ht, flatTysB_mem h t ht⟩

/-- The types of the values of `W` are flat, and hold those of their parts. -/
theorem flatTys_inst : FlatTys P (InstTy P W) where
  tuple h t ht := by
    obtain ⟨h1, h2⟩ := h
    simp only [detB, flatTyB] at h1 h2
    exact ⟨Inox.Quotient.detBs_mem h1 t ht, flatTysB_mem h2 t ht⟩
  set h := by simp [InstTy, flatTyB] at h
  map h := by simp [InstTy, flatTyB] at h
  adt {s c tps Fs} h hc F hF := by
    have h1 := h.1
    simp only [detB, Bool.and_eq_true] at h1
    have h2 := flatTyB_ok h.2
    simp only [HasTyOk, Bool.and_eq_true] at h2
    have hs : ctorSort P c = some s ∧ ∃ ts, fieldTys P c tps = some ts := by
      cases P with
      | Program fs cs ss is fe ft =>
      simp only [ctorTys, pCs, pSs] at hc
      simp only [ctorSort, fieldTys]
      split at hc
      · next hk hl =>
        split at hc
        · next he =>
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          obtain ⟨rfl, -⟩ := he
          simp only [hk, hl]
          exact ⟨trivial, _, rfl⟩
        · cases hc
      · cases hc
    obtain ⟨hs, ts, hf⟩ := hs
    obtain ⟨Fs', h3, rfl⟩ := ctorTys_of_fieldTys hs hf h2.1
    cases hc.symm.trans h3
    exact flat_fields hW h1.2 hs hf F hF
  ok h := flatTyB_ok h.2
  coll {T} h := by
    have := h.2
    cases T <;> first | rfl | simp [flatTyB] at this

/-- The types of variables: flat ones of `W`, and sets and maps of them. -/
theorem collTys_inst : ClosedTys (pCs P) (pSs P) (fun T => collTyB P W T = true) where
  tuple {ts} h t ht := collTyB_flat ((flatTys_inst hW).tuple (ts := ts) (by
    simp only [collTyB, Bool.and_eq_true] at h; exact h) t ht)
  set h := by simpa only [collTyB] using h
  map h := by simpa only [collTyB, Bool.and_eq_true] using h
  adt h hc F hF := collTyB_flat ((flatTys_inst hW).adt (by
    simp only [collTyB, Bool.and_eq_true] at h; exact h) hc F hF)

omit hW in
/-- The values of flat types hold collections in the values of sorts only. -/
theorem stored_flat {O : Oracle} {T : Ty} {v : Value} (h : HasE O P T v) :
    flatTyB (pSs P) T = true → Stored O P T v := by
  induction h with
  | tuple hl _ ih =>
    intro hT
    simp only [flatTyB] at hT
    exact .tuple fun p hp => ih p hp (flatTysB_mem hT _ (List.of_mem_zip hp).2)
  | @prim T v h => intro hT; refine .flat ?_; cases T <;> first | rfl | cases h
  | set | bag | map => intro hT; simp [flatTyB] at hT
  | _ => intro _; exact .flat rfl

/-- **What the input constructs has a type of its sort**, at the instances of `W`. -/
theorem constructsTyped_flat {O : Oracle} {P0 : Program} (hT : O.TypingWF P0) (hO : O.Sound)
    {Gs : Graph} {T : Id → List Ty → Option (Id × List LK)} {E : Id → Bool}
    (hE : ∀ {c s : Id} {θ : List Ty} {ks : List LK}, T c θ = some (s, ks) → E s = true →
      ∃ s0, ctorSort P c = some s0 ∧ inList W s0 θ = true ∧ simpleA θ = true) :
    ConstructsTyped Gs O P T E := by
  intro A fuel env c s args vs w ks ts _ hw hk hs hf hn hx
  obtain ⟨s0, hc, hi, hθ⟩ := hE hk hs
  obtain ⟨k, fs, hk⟩ := Inox.Quotient.ctorSort_ok hc
  have hD := detSorts_flat hW
  obtain ⟨hinv, hsm, -⟩ := hD _ _ _ _ _ hi hk
  have hv := flat_fields hW hi hc hf
  have hS : ∃ m ys eq, lookup_sort (sorts P) s0 = .Ok (.Sort m ys none eq) ∧
      ts = erase_all (Intended.resolveA (bind_types ys
        (erase_all (O.resolve_all (env_types env) args)) []) (param_types fs)) ∧
      w = .ADTV c (erase_all (O.resolve_all (env_types env) args)) vs := by
    cases P with
    | Program fns cs ss is fe ft =>
    simp only [ctors, sorts, fieldTys] at hk hf hinv ⊢
    simp only [hk] at hf
    simp only [fconstructA, hk] at hw
    split at hf
    · next m ys inv eq hl =>
      cases hinv _ _ _ _ hl
      cases hf
      simp only [hl] at hw
      cases hw
      exact ⟨_, _, _, hl, rfl, rfl⟩
    · cases hf
  obtain ⟨m, ys, eq, hs, rfl, rfl⟩ := hS
  refine ⟨s0, .Env [] [], _, hc, hT.detC _ _ (Inox.Quotient.adt_closed hT hO hk hs hθ ?_
    fun i h => by cases h)⟩
  refine Inox.Quotient.params_closed hT hθ hsm ?_ fun p hp => ?_
  · simpa [eraseAll_length, Inox.Quotient.resolveA_length, param_types_len] using hn
  · have h := hv _ (List.of_mem_zip hp).2
    exact Inox.Quotient.hasE_closed hT hO hD.fields hD.inv (hx p hp) h.1
      (stored_flat (hx p hp) h.2)

end

/-! ## The check of a link -/

/-- The instances of the datatypes of the input that the link `L` lowers. -/
def quotInsts (R : InputRead) (L : Link) : List (Id × List Ty) :=
  ((L.μ.filterMap fun (T, _) => match T with
    | .ADTType s tps => some (s, erase_all tps)
    | _ => none) ++
  (quotTab R L).filterMap fun (c, θ, _, _) => (ctorSort R.program c).map (·, θ)).foldl
    (fun W p => if inList W p.1 p.2 then W else W ++ [p]) []

/-- The check of the types of an input with quotients, for a link that keeps the equality of the
instances `es`: these are of sorts whose values are compared, and the types of the variables, those
of the quotients that the link lowers and the instances `es` are of `quotInsts`, which are flat, but
for the variables of sets and maps, whose elements are of flat types. -/
def quotTypesCheck (R : InputRead) (L : Link) (es : List Id) : Bool :=
  let P := R.program
  let W := quotInsts R L
  W.all (flatInst P W) && cmpSortsB P &&
  es.all (fun s => cmpT (cmpSorts P) false (.ADTType (L.srt s) (L.instTargs R s))) &&
  R.vars.all (fun p => collTyB P W (erase p.2)) &&
  L.μ.all (fun (T, _) => match T with
    | .ADTType s tps => allCtors P s fun c => (sort_equality P c).isNone ||
        (simpleA tps && inList W s tps)
    | _ => true) &&
  (quotTab R L).all (fun (c, θ, s, _) => !es.contains s || match ctorSort P c with
    | some s0 => inList W s0 θ && simpleA θ
    | none => false) &&
  (ctors P).any fun k => (sort_equality P (ctorId k)).isSome

/-- What the solver assumes of the quotients of the input `R`: `QuotientAssumption`, of the
representations that are compared (`cmpSorts`), for the program of `R` and the constraints on its
variables that are lowered. -/
def InputRead.QuotientsOk (O : Oracle) (R : InputRead) : Prop :=
  QuotientAssumption (LinkRep (cmpSorts R.program) O R.program) O R.program (fieldShapes R.program)
    (fun _ => none) (R.vars.map fun p => (p.1, R.tyOf p.1 p.2)) R.final

section
variable [FunTyping] {O : Oracle} {R : InputRead} {r : TermSteps} {L : Link}

/-- **A solution of an input with quotients gives one of the query**, where the checks of the link
hold, under what the solver assumes of the quotients. -/
theorem quot_model_checked (hO : O.Sound) (hTW : O.TypingWF R.program)
    (hTQ : O.TypingWF (linkProgram R r L)) (hsrc : sourceCheck r = true) {Q : Quots} {es : List Id}
    (hQL : L.quots = some Q) (hq : quotLinkCheck R r L Q es = true)
    (hchk : firstOrderCheck R r L = true) (htyped : typedCheck R r L = true) (hft : R.funTysOk = true)
    (hty : quotTypesCheck R L es = true)
    (hinst : ‹FunTyping› = mkTyping (linkHs R r L)) (hA : HasQuotients R.program → R.QuotientsOk O)
    {vs : List Value} (hSol : InputSolution O R vs) :
    ∃ vs', let G := linkGraph (cmpSorts R.program) O R L Q es
      QuotCtx (cmpSorts R.program) O R r L Q es vs' ∧ (∀ e ∈ r.equations, G (sigOf e).name = none) ∧
      FreeOk G O (linkProgram R r L) (dataOf r) (sigsR r) (freeSigs r) ∧
      List.Forall₂ (fun v T => O.has_type (linkProgram R r L) (Env.Env [] []) v T = true) vs'
        ((varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query).map Prod.snd) ∧
      SolutionQ G O (linkProgram R r L) (dataOf r) (sigsR r)
        (varsOf r.tuples (fnVars r.tuples r.fns) (sigsR r) r.query)
        (queryOf r.tuples (appIds r) r.query) vs' := by
  simp only [quotTypesCheck, Bool.and_eq_true, List.all_eq_true] at hty
  obtain ⟨⟨⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩, t7⟩ := hty
  have hHQ : HasQuotients R.program := by
    obtain ⟨k, -, h⟩ := List.any_eq_true.mp t7
    obtain ⟨f, h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_, f, h⟩
  have hA := hA hHQ
  have hTab := quotTab_in R L
  have hK : QuotKinds R.program (L.ctorKinds R) es.contains (L.instTargs R) L.srt := by
    simp only [quotLinkCheck, Bool.and_eq_true] at hq
    exact quotKinds_of_check hTab hq.1.1.1.1.1.1.1.1.1.2
  have hN := flatTys_inst t1
  have hD := detSorts_flat t1
  refine quot_model hO hTW hTQ hsrc hQL hq hchk htyped hft hinst hHQ (sortsCmp_cmpSorts t2)
    (fun s hs => t3 s (List.contains_iff_mem.mp hs)) (collTys_inst t1) (fun p hp => t4 p hp)
    (repsOfTy_chosen hO hTW hA.laws (fun h h' => hK.inj h h') hN fun _ _ _ _ _ _ h => by
      simp only [collTyB, Bool.and_eq_true] at h; exact h)
    (repsTyped_chosen hO hTW hA.laws (fun h h' => hK.inj h h') hD.fields hD.inv ?_) hA
    (constructsTyped_flat t1 hTW hO ?_) hSol
  · intro s tps s' hm c fs hc hne
    have h := allCtors_ok (t5 _ hm) (c := c) (by
      revert hc
      cases R.program
      simp only [pCs, ctorSort]
      intro hc
      rw [hc])
    simp only [Bool.or_eq_true, Option.isNone_iff_eq_none, hne, false_or, Bool.and_eq_true] at h
    exact h
  · intro c s θ ks h hs
    have h6 := t6 _ (hTab _ _ _ _ h)
    simp only [hs, Bool.not_true, Bool.false_or] at h6
    split at h6
    · next s0 h0 =>
      simp only [Bool.and_eq_true] at h6
      exact ⟨s0, h0, h6.1, h6.2⟩
    · cases h6

end

end Inox.Joined
