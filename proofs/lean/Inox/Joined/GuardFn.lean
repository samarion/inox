/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.FnLink
import Inox.Joined.GuardElem
import Inox.Joined.GuardLink
import Inox.Joined.ParamSyms

/-!
# Typing symbols guard the parameters of types whose values have function values inside

A value of the sort of a type with a kind along the type (`Link.fnK`), at which the typing symbol of the
type is `true`, is what a value of the type is lowered to (`guardUp_fn`): the symbol says that a code
inside of it stands for a function value of the type of its dispatcher (`Mng.ct`), and in the parts that it
says nothing of, those that no lookup in a map finds and the fields of datatypes, every integer does
(`FnOnto`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered Inox.Simplified

variable {L : Link} {R : InputRead}

theorem gk_spec {T : Ty} {k : LK} (h : L.gk R T = some k) :
    R.clTy T = true ∧ isFnTy T = false ∧ L.fnK R (alongSig T) = some k ∧ k.noFn = true ∧
      (sigIn T = true → closedIn 100 [] (sigComp T) = true) := by
  unfold Link.gk at h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.mp h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hc
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨hc.1.1, hc.1.2, h1, h2, fun hs => hc.2.resolve_left (by simp [hs])⟩

theorem alongSig_of_not {T : Ty} (h : sigIn T = false) : alongSig T = T := by simp [alongSig, h]

/-- `alongSig` has the erasure of the type. -/
theorem erase_alongSig (T : Ty) : erase (alongSig T) = erase T := by
  unfold alongSig
  split
  · exact erase_sigComp T
  · rfl

/-- The values of a type are of the type along which they are lowered. -/
theorem ofTy_alongSig {cs : List Constructor} {ss : List ADTSort} {T : Ty} {v : Value}
    (h : OfTy cs ss T v) : OfTy cs ss (alongSig T) v := by
  unfold alongSig
  split
  · exact ofTy_sigComp h
  · exact h

mutual
/-- A type of elements (`ekOf`) has no dependent tuples among its components. -/
theorem ekOf_sigIn {τ : List (Id × Id)} {ds : Insts} :
    ∀ {T : Ty} {k : LK}, ekOf τ ds T = some k → sigIn T = false
  | .RefinementType _ T _, _, h => by
    simp only [ekOf] at h; simp only [sigIn]; exact ekOf_sigIn h
  | .TupleType Ts, _, h => by
    simp only [ekOf, Option.map_eq_some_iff] at h
    obtain ⟨_, h, -⟩ := h
    simp only [sigIn]; exact ekOfs_sigIns h
  | .SigmaType _ _, _, h => by simp [ekOf] at h
  | .IntegerType, _, _ | .BooleanType, _, _ | .RealType, _, _ | .StringType, _, _ | .CharType, _, _
  | .UnitType, _, _ | .RoundingModeType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _
  | .TypeParameter _, _, _ | .ADTType _ _, _, _ | .SetType _, _, _ | .MapType _ _, _, _
  | .BagType _, _, _ | .PropType, _, _ | .FunctionType _ _, _, _ | .PiType _ _, _, _ => by simp [sigIn]
theorem ekOfs_sigIns {τ : List (Id × Id)} {ds : Insts} :
    ∀ {Ts : List Ty} {ks : List LK}, ekOfs τ ds Ts = some ks → sigIns Ts = false
  | [], _, _ => rfl
  | T :: Ts, _, h => by
    simp only [ekOfs] at h
    split at h
    · next h1 h2 => simp only [sigIns, ekOf_sigIn h1, ekOfs_sigIns h2, Bool.or_self]
    · cases h
end

variable [FunTyping] [FunCodes]

/-- `DataOnto` of the datatypes of `kf`: the values of those of `ontoKf` are what values of the input are
lowered to by those of their fields (`kind_onto`). -/
theorem dataOnto_kf {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {r : TermSteps} {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {G : Graph} {C : Codes} {CT : DCodes} {Cd : Id → Value → Prop} {up : Value → Value}
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kf = true)
    (hfn : FnOnto (L.sig R).cmap C CT (L.cgFn R) (L.ontoFn R)) (hkf : L.kfOk R = true)
    (hU : UpOk G O R.program (programWithR (dataOf r) Rf eqs extra fe) (L.sig R) C Cd up (lowM R r L) CT)
    (n : Nat) :
    DataOnto O (programWithR (dataOf r) Rf eqs extra fe) (L.sig R).cmap C CT L.τ L.τs L.kfdom L.nmE
      (L.sig R).eqSorts (L.ontoKf R r) L.μ n :=
  kind_onto (E := (L.sig R).eqSorts) hO hTW (kindsF_link hkf) (dataTyF_link hrm) hfn hK
    (ElCtors.fo (link_elKinds L R)) foA_spec
    (fun _ _ _ h => ⟨(ontoKf_spec h).2.2.2, (ontoKf_spec h).2.2.1⟩) (fun a c s h1 h2 E w hw => by
      obtain ⟨i, rfl⟩ := hU.wrap w a c s E (by simp only [Link.sig, h1, h2]) hw
      exact ⟨i, [], rfl⟩) n

/-- `GuardUp` of a parameter of a type `T` lowered along it (`Link.gk`), where the graph answers its
typing symbol by `typingGB` at the kind of the type along it, with the meaning that the value it finds is
of the type of the parameter, and that its codes are those of the dispatchers. -/
theorem guardUp_fn {G : Graph} {O : Oracle} (hO : O.Sound) {P : Program} (hTW : O.TypingWF R.program)
    (hTP : O.TypingWF P) {D : List Data} (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {Cd : Id → Value → Prop} {cd : Ty → Value → Int} {dk : Id → List Ty → Bool} {ns : List Id}
    (hfn : FnOnto (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) (L.cgFn R) (L.ontoFn R))
    (hU : ∀ n, DataOnto O P (L.sig R).cmap (codesT O R.program cd) (linkCT O cd R L) L.τ L.τs L.kfdom L.nmE
      (L.sig R).eqSorts dk L.μ n) (hdk : ∀ s Us, dk s Us = true → L.kfdom s Us = true)
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hCd : ∀ F g ps b e, L.cgFn R (erase F) = some g →
      TCV O R.program (erase F) (.ClosureV ps b e) → Cd g (.ClosureV ps b e))
    (hns : fieldDataN ns D = true) {g : Id} {T : Ty} {k : LK} (hk : L.gk R T = some k)
    (hok : ekTyOk D L.τ L.τs L.μ (alongSig T) = true)
    (hm : rightTy (ontoTy L.τs dk (L.ontoFn R)
      (foA (L.sig R).eqSorts L.τ L.kfdom L.nmE (L.cgFn R))) (alongSig T) = true)
    (hn : fieldTyN ns (lowTy L.τs L.μ (alongSig T)) = true)
    (hwf : ∀ E w, O.WF (.has_type P E w (lowTy L.τs L.μ (alongSig T)))) (hcl : closedIn 100 [] T = true)
    {m : Mng} (hty : m.ty = some (lowTy L.τs L.μ (alongSig T))) (hct : m.ct = linkCT O cd R L)
    (hG : G g = some (typingGB m D O R.program (L.sig R).cmap
      (L.fnCodes O cd R (codesT O R.program cd) T) (.Env [] []) k T)) :
    GuardUp G O R.program P (L.sig R) (codesT O R.program cd) Cd (linkCT O cd R L) (some g) T
      (lowTy L.τs L.μ (alongSig T)) k := by
  obtain ⟨hclT, hnf, hfk, hnk, -⟩ := gk_spec hk
  obtain ⟨hkf, hkA, hkeys⟩ := fnK_spec hfk
  have hEl := link_elKinds L R
  have hCl := link_clKinds L R
  intro E' w
  refine ⟨hwf E' w, fun hwt => ⟨_, ⟨_, hG, rfl⟩, fun hb E0 hE0 => ?_⟩⟩
  have hw : HasV D w (lowTy L.τs L.μ (alongSig T)) := hasV_of_has_type_k hO hD hns hPD (sizeOf w + 1) w _ E'
    (Nat.lt_succ_self _) hn (ek_frag hF hok) (hwf E' w) hwt
  obtain ⟨v', htr, hv', k2, hlk, v, ht, hvk⟩ :=
    typingGB_typed hnf hty hw (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
  cases like_eq hnk hlk
  rw [fnCodes_none (fnTyGraph_noFn hnf), hct] at hvk
  have htc : TCV O R.program (erase T) v := tcv_of_clTy hO hTW hclT ht
  have hc := (trV_canonD_eq hD (ek_eq hF hok) hv' hw).mp htr
  have hvw : VK (L.sig R).cmap (codesT O R.program cd) k v w (linkCT O cd R L) :=
    kA_right (E := (L.sig R).eqSorts) (Q := (L.sig R).clSorts) (cg := L.cgFn R) hO hTP (hU _) hfn hK
      hEl.fo foA_spec
      (fun s Us _ h => by
        obtain ⟨_, _, _, _, _, _, hE, -⟩ := kfOk_spec hkf (hdk s Us h); exact hE) hEl.1
      (fun c s tps ks hks hs => keysFos_of_cl hCl.2.1 (hCl.2.2 _ _ _ _ hks hs)) hkA hm
      (Nat.lt_succ_self _) hwt hvk hc
  refine ⟨v, hTW.not_false (q := .has_type R.program E0 v T) ?_,
    fnK_has hfk hCd (ofTy_alongSig (ofTy_of_tcv htc)) (by rwa [erase_alongSig]), hvw⟩
  obtain ⟨tys0, vars⟩ := E0
  simp only [env_types] at hE0
  subst hE0
  have := hTW.respecting _ _ (sq_has_type_closed (P := R.program) (v := v) (tys := [])
    (E := []) (E' := vars) hcl)
  simp only [Oracle.answer] at this
  exact this.symm.trans ht

end Inox.Joined
