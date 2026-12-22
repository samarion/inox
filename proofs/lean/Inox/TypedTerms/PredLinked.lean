/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.TypedTerms.Preds
import Inox.TypedTerms.PredData
import Inox.Joined.Link
import Inox.Joined.Names
import Inox.Joined.FunRec

/-!
# The predicates of an input that is linked to its query

`linkPred` is what `predTr` reads of a query that a link gives the input: the lowering of the link,
with its lambdas, and the kinds of its datatypes and of its function values:

- the values of a datatype, at the type arguments of the instance of its sort, are of the kind of
  the sort where their fields are of the kinds of the fields (`dataH`), and those of the sorts of
  `linkSorts` have no function values in them;
- a function value of the type, without its refinements, of those that a dispatcher applies is of
  the kind of the dispatcher.

`linkPred_ok` is `predTr_ok` for it.
-/

namespace Inox.TypedTerms

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Bridge Inox.Semantics Inox.Lowered Inox.Joined

/-- The values of the type of the function values of a dispatcher are of its kind. -/
def linkFnH (R : InputRead) (L : Link) (tenv : List TypeBinding) (T : Ty) (k : LK) : Bool :=
  match k with
  | .code g | .fn g _ => match L.appTy R g with
    | some (.FunctionType Ts U) => recOk R.ctors R.sorts (.FunctionType Ts U) &&
      sameClosed tenv T (erase (.FunctionType Ts U))
    | _ => false
  | _ => false

/-- The values of a datatype type are of the kind of its sort, at the instance of the link, and
those of the type of the function values of a dispatcher are of its kind. -/
def linkAtomH (R : InputRead) (L : Link) : List TypeBinding → Ty → LK → Bool :=
  dataH R.ctors R.sorts (L.sig R).kinds (linkFnH R L) 32

/-- The sorts whose values have no function values in them. -/
def linkSorts (R : InputRead) (L : Link) : List Id :=
  cloSorts R.ctors (L.sig R).kinds R.sorts.length (R.sorts.map fun | .Sort s _ _ _ => s)

/-- The values of the sorts of `linkSorts` have no function values in them. -/
def linkAtomR (R : InputRead) (L : Link) : LK → Bool
  | .data s => (linkSorts R L).contains s
  | _ => false

/-- What `predTr` reads of a query that the link `L` gives the input `R`. -/
def linkPred (R : InputRead) (r : TermSteps) (L : Link) : PredSig where
  data := dataOf r
  sigs := sigsR r
  low := L.sig R
  lams := L.lamCode
  atomH := linkAtomH R L
  atomR := linkAtomR R L
  atomC tenv T := match Intended.resolveT tenv T with | .ADTType s _ => [.data s] | _ => []
  noLams := L.lm.isEmpty && L.lc.isEmpty
  plain := (L.refinements R).isEmpty
  plainNs := plainNames (L.refinements R) (dataOf r)

/-- The program of the query, whose constructors have the refinements of the fields of the input,
has the datatypes that the quantifiers of `linkPred` range over without refinements. -/
theorem linkPred_plain {R : InputRead} {r : TermSteps} {L : Link} {eqs : List Equation}
    {extra : List FunDef} {fe : FunctionEquality} {P : Program}
    (hP : P = programWithR (dataOf r) (L.refinements R) eqs extra fe) :
    ((linkPred R r L).plain = true → ProgPlain (dataOf r) P) ∧
      PlainOn (linkPred R r L).plainNs (dataOf r) P := by
  exact ⟨fun h => progPlain_programWithR_nil hP (List.isEmpty_iff.mp h), hP ▸ plainOn_programWithR⟩

/-- The constructors that have kinds are those of the input. -/
theorem link_kinds_mem {R : InputRead} {L : Link} {c : Id} {x : Id × List Ty × List LK}
    (h : (L.sig R).kinds c = some x) : ∃ s fs, Constructor.Constructor c s fs ∈ R.ctors := by
  simp only [Link.sig] at h
  split at h
  · next hc =>
    obtain ⟨rfl, hm⟩ := Inox.TypedTerms.lookup_ctor_mem hc
    exact ⟨_, _, hm⟩
  · cases h

/-- What the kinds of `linkPred` say, where the function values of the type of a dispatcher are
those that it applies. -/
theorem atomsOk_link {O : Oracle} (hO : O.Sound) {R : InputRead} (hTW : O.TypingWF R.program)
    {r : TermSteps} {L : Link} {C : Codes} {Cd : Id → Value → Prop} {CT : DCodes}
    (hC : ∀ g T v, L.appTy R g = some T → FunPlain O R T v →
      (∀ E, O.has_type R.program (.Env [] E) v (erase T) = true) → Cd g v) :
    AtomsOk O R.program (linkPred R r L).low.ctors C (linkPred R r L).low.kinds Cd CT
      (linkPred R r L).atomH (linkPred R r L).atomR where
  has tenv T k h bs v hv := by
    refine dataH_sound (Cd := Cd) hO hTW (fun tenv T k h bs v hv => ?_) h bs v hv
    have hfn : ∀ g Ts U, L.appTy R g = some (.FunctionType Ts U) →
        recOk R.ctors R.sorts (.FunctionType Ts U) = true →
        sameClosed tenv T (erase (.FunctionType Ts U)) = true → Cd g v := by
      intro g Ts U hg hr hs
      have ht : ∀ E, O.has_type R.program (.Env [] E) v (erase (.FunctionType Ts U)) = true :=
        fun E => (has_type_sameClosed hTW hs bs E v).symm.trans hv
      exact hC g _ v hg (funPlain_of_erase hO hTW hr (ht [])) ht
    unfold linkFnH at h
    split at h
    · split at h
      · next hg =>
        simp only [Bool.and_eq_true] at h
        exact .code (hfn _ _ _ hg h.1 h.2)
      · cases h
    · split at h
      · next hg =>
        simp only [Bool.and_eq_true] at h
        exact .fn (hfn _ _ _ hg h.1 h.2)
      · cases h
    · cases h
  rel k h v w hv hw := by
    change linkAtomR R L k = true at h
    cases k with
    | data s =>
      have hr : VR (linkPred R r L).low.ctors C v w := hw
      simp only [VK]
      cases CT.plain
      · exact ⟨hr, .noClo (noClo_sound (cloSorts_ok _ _ _ _) (fun _ _ => link_kinds_mem) hv h)⟩
      · exact hr
    | _ => cases h

/-- What `predTr` gives of a predicate of a linked input that holds is true, in the models where the
calls of the query agree with their evaluation. -/
theorem linkPred_ok [FunTyping] [FunCodes] {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead}
    (hTW : O.TypingWF R.program) (hty : LogosTyping) {r : TermSteps} {L : Link}
    {P : Program} {C : Codes} {Cd : Id → Value → Prop} {CT : DCodes} {Γ : List (Id × Ty)}
    {env : Env} {M : SmtModel}
    (hS : SigOk (dataOf r) (sigsR r)) (hFo : FoData (dataOf r)) (hPD : ProgData (dataOf r) P)
    (hpl : (linkPred R r L).plain = true → ProgPlain (dataOf r) P)
    (hpn : PlainOn (linkPred R r L).plainNs (dataOf r) P) (hct : ∀ m, CallTy G O P (dataOf r) (sigsR r) m)
    (hH : HoldsEval O R.program) (hL : LowerTruth G O R.program P C Cd (L.sig R) CT)
    (hC : ∀ g T v, L.appTy R g = some T → FunPlain O R T v →
      (∀ E, O.has_type R.program (.Env [] E) v (erase T) = true) → Cd g v)
    (hw : model_wf M) (hM : Agrees G O P (dataOf r) (sigsR r) Γ env M) :
    PredOk (dataOf r) O R.program (L.sig R).ctors C CT M (predTr (linkPred R r L)) :=
  predTr_ok (c := linkPred R r L) hO hTW hty hS hFo hPD hpl hpn hct hH hL (atomsOk_link hO hTW hC)
    (fun h x => by
      simp only [linkPred, Bool.and_eq_true, List.isEmpty_iff] at h ⊢
      simp [Link.sig, h.1, h.2])
    hw hM.1 hM.2.2

end Inox.TypedTerms
