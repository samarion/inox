/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Foralls
import Inox.Joined.KindUp
import Inox.Joined.LinkRich

/-!
# The datatypes of a link in the types of the parameters of quantifiers

What the guards and the counterexamples of quantifiers need of the datatypes in the types of the
parameters holds of those of a link (`Link.witDs`): the values that Inox gives them are of `OfTy`
(`LinkInsts.ofTy`), and every value of their datatypes in the query is what one of theirs is lowered
to (`LinkInsts.dataUp`), where the check of `Link.upData` accepts them.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys substParams)

theorem filterFix_sub {α : Type} {ok : List α → α → Bool} : ∀ {n : Nat} {S : List α} {x : α},
    x ∈ filterFix ok n S → x ∈ S
  | 0, _, _, h => h
  | n + 1, S, x, h => by
    unfold filterFix at h
    dsimp only at h
    split at h
    · exact h
    · exact (List.mem_filter.mp (filterFix_sub h)).1

variable {L : Link} {R : InputRead} {r : TermSteps}

/-- The instances of `Link.instFix` are of `kd`, and accepted by `chk` with these instances. -/
theorem instFix_spec {chk : (Id → List Ty → Bool) → Id → List Ty → Bool} {s : Id} {Us : List Ty}
    (h : L.instFix chk s Us = true) : L.kdom s Us = true ∧ chk (L.instFix chk) s Us = true := by
  have h0 := h
  simp only [Link.instFix, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨s', Us'⟩, hm, rfl, he⟩ := h
  cases tysEqB_eq he
  have h1 := List.all_eq_true.mp (filterFix_all (Nat.lt_succ_self _)) _ hm
  refine ⟨?_, h1⟩
  simp only [Link.kdom, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨_, filterFix_sub hm, rfl, he⟩

theorem fieldsAll_spec {s : Id} {Us : List Ty} {ok : List Ty → Bool} (h : fieldsAll R s Us ok = true)
    {c : Id} {fs : List Param} (hc : lookup_ctor R.ctors c = .Ok (.Constructor c s fs)) :
    ok (fieldsAt R.ctors R.sorts s Us c) = true := by
  simpa using List.all_eq_true.mp h _ (Inox.Simplified.lookup_ctor_mem hc).1

/-- What the checks of `Link.upKd` say of a datatype. -/
theorem upKd_spec {s : Id} {Us : List Ty} (h : L.upKd R r s Us = true) :
    L.kdOk R = true ∧ L.kdom s Us = true ∧
      (∀ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) →
        upTys L.τs (L.upKd R r) (fieldsAt R.ctors R.sorts s Us c) = true) ∧
      ∀ c' d i fs', findCtor (dataOf r) c' = some (d, i, fs') → d.name = lowData L.μ s Us →
        ∃ c fs, lookup_ctor R.ctors c = .Ok (.Constructor c s fs) ∧
          (L.sig R).ctors c (erase_all Us) = some c' := by
  unfold Link.upKd at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hk, h⟩ := h
  obtain ⟨hd, h1⟩ := instFix_spec h
  simp only [Bool.and_eq_true] at h1
  refine ⟨hk, hd, fun c fs hc => ?_, fun c' d i fs' hf hn => ?_⟩
  · have := fieldsAll_spec h1.1 hc
    have he : L.upKd R r = L.instFix (fun dk s tps => fieldsAll R s tps (upTys L.τs dk) &&
        (dataOf r).all fun d => d.name != lowData L.μ s tps || d.ctors.all fun p =>
          R.ctors.any fun | .Constructor c _ _ => (match lookup_ctor R.ctors c with
              | .Ok (.Constructor c0 s0 _) => c0 == c && s0 == s
              | _ => false) && (L.sig R).ctors c (erase_all tps) == some p.1) := by
      funext s tps; simp only [Link.upKd, hk, Bool.true_and]
    rw [he]; exact this
  · obtain ⟨hdm, hcm⟩ := findCtor_spec hf
    have h2 := List.all_eq_true.mp h1.2 d hdm
    simp only [hn, bne_self_eq_false, Bool.false_or] at h2
    have h3 := List.all_eq_true.mp h2 _ (List.mem_of_getElem? hcm)
    obtain ⟨⟨c, s1, fs1⟩, -, h4⟩ := List.any_eq_true.mp h3
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    obtain ⟨h4, h5⟩ := h4
    split at h4
    · next c0 s0 fs hl =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨_, fs, hl, h5⟩
    · cases h4

/-- The instances `ds` are named as the link names them, and those of `ds.rich` are of `Link.ds`. -/
structure LinkInsts (L : Link) (R : InputRead) (ds : Insts) : Prop where
  name : ds.name = L.nm
  rich : ds.rich = L.richAt R
  has : ∀ s, ds s = true → L.elemData R s = true

theorem linkInsts_wit : LinkInsts L R (L.witDs R) := ⟨rfl, rfl, fun s h => by
  simp only [Link.witDs, Link.witData, Bool.and_eq_true] at h; exact h.1⟩

theorem linkInsts_ds : LinkInsts L R (L.ds R) := ⟨rfl, rfl, fun _ h => h⟩

/-- The kinds of the instances of a link are those of `Link.ds`. -/
theorem LinkInsts.ds {ds : Insts} (h : LinkInsts L R ds) {s : Id} {Us : List Ty} {e : LK}
    (he : ekOf L.τ ds (.ADTType s Us) = some e) : ekOf L.τ (L.ds R) (.ADTType s Us) = some e := by
  simp only [ekOf, h.name, h.rich] at he ⊢
  split at he
  · next hr => cases he; rw [ite_eq_left_iff.mpr fun hn => absurd hr hn]; rfl
  · next hr =>
    split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true] at hs
    have h1 : (L.ds R).rich s Us = false := by simpa using hr
    have h2 : L.ds R s = true := h.has s hs.2
    simp [h1, h2, hs.1]

/-- The kinds of the instances of a link that are of `kd` are those of the types of their fields. -/
theorem LinkInsts.kind {ds : Insts} (h : LinkInsts L R ds) {s : Id} {Us : List Ty} {e : LK}
    (hd : L.kdom s Us = true) (he : ekOf L.τ ds (.ADTType s Us) = some e) :
    ekOf L.τ (kindInsts L.kdom L.nm) (.ADTType s Us) = some e := by
  simp only [ekOf, h.name] at he
  have hk : ekOf L.τ (kindInsts L.kdom L.nm) (.ADTType s Us) =
      some (.data (L.nm s (erase_all Us))) := by simp [ekOf, kindInsts, hd]
  rw [hk]
  split at he
  · exact he
  · split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
    obtain ⟨rfl, hs⟩ := hs
    rw [show erase_all [] = [] by simp [erase_all], (elemData_spec (h.has s hs)).1.2.2.1]

theorem kd_elK (hk : L.kdOk R = true) (s : Id) (Us : List Ty) (e : LK)
    (h : ekOf L.τ (kindInsts L.kdom L.nm) (.ADTType s Us) = some e) :
    elK (L.sig R).eqSorts e = true := by
  obtain ⟨hd, rfl⟩ := ekOf_kind h
  exact (kdOk_spec hk hd).choose_spec.choose_spec.2.2.2.2.1

theorem LinkInsts.elK {ds : Insts} (h : LinkInsts L R ds) (s : Id) (Us : List Ty) (e : LK)
    (he : ekOf L.τ ds (.ADTType s Us) = some e) : Lowered.elK (L.sig R).eqSorts e = true := by
  simp only [ekOf, h.name, h.rich] at he
  split at he
  · next hr => cases he; exact (richAt_spec hr).2.2.2
  · split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true] at hs
    exact (elemData_spec (h.has s hs.2)).2.1

variable [FunTyping] [FunCodes]

section
variable {O : Oracle} {C : Codes} {CT : DCodes}

/-- `DataUp` of the instances of a link: the values of the datatypes of `upKd` are what values of the
input are lowered to by those of their fields (`kind_up`), and those of the others by `UpOk`. -/
theorem LinkInsts.dataUp {ds : Insts} (h : LinkInsts L R ds) (hO : O.Sound) {PW : Program}
    (hTW : O.TypingWF PW) {Rf : List Refinement} {eqs : List Equation} {extra : List FunDef}
    {fe : FunctionEquality} {G : Graph} {Cd : Id → Value → Prop} {up : Value → Value}
    (hK : ∀ c tps d tps' c', (L.sig R).cmap c tps = some c' → (L.sig R).cmap d tps' = some c' → c = d)
    (hrm : richMapOk R.ctors R.sorts (L.sig R).ctors (dataOf r) L.τ L.τs L.μ L.kd = true)
    (hU : UpOk G O R.program (programWithR (dataOf r) Rf eqs extra fe) (L.sig R) C Cd up (lowM R r L) CT)
    (n : Nat) :
    DataUp O (programWithR (dataOf r) Rf eqs extra fe) (L.sig R).cmap C CT L.τ L.τs ds
      (L.upData R r) L.μ n := by
  have hwrap : ∀ a c s, L.τ.lookup a = some c → L.τs.lookup a = some s → ∀ E w,
      O.has_type (programWithR (dataOf r) Rf eqs extra fe) E w (.ADTType s []) = true →
        ∃ i tps, w = .ADTV c tps [.IntV i] := fun a c s h1 h2 E w hw => by
    obtain ⟨i, rfl⟩ := hU.wrap w a c s E (by simp only [Link.sig, h1, h2]) hw
    exact ⟨i, [], rfl⟩
  refine ⟨fun s Us e he hd => ?_, hwrap⟩
  simp only [Link.upData, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.isEmpty_iff,
    beq_iff_eq] at hd
  rcases hd with hd | ⟨⟨rfl, hs⟩, ⟨s0, Ts, s'⟩, hm, ⟨rfl, rfl⟩, rfl⟩
  · have hk := (upKd_spec hd).1
    exact (kind_up (nm := L.nm) (E := (L.sig R).eqSorts) hO hTW (kindsA_link hk) (dataTyA_link hrm) hK
      (ElCtors.fo (link_elKinds L R)) (fun s Us e h => elK_foK (kd_elK hk s Us e h))
      (fun s Us _ h => ⟨(upKd_spec h).2.2.2, (upKd_spec h).2.2.1⟩) hwrap n).data s Us e
      (h.kind (upKd_spec hd).2.1 he) hd
  · intro E w _ hw
    obtain ⟨hn, hel, -⟩ := elemData_spec hs
    have hnm : L.nm s0 [] = s0 := hn.2.2.1
    obtain rfl : e = .data s0 := by
      simp only [ekOf, h.name, erase_all, hnm] at he
      split at he
      · cases he; rfl
      · split at he <;> cases he
        rfl
    obtain ⟨-, h1, h2⟩ := hU.data w s0 [] _ (.Env [] []) E hm rfl hw
    have hf : fieldKindOfTy (L.sig R).instOf (.ADTType s0 []) = .data s0 := by
      simp [fieldKindOfTy, erase_all]
    rw [hf] at h1 h2
    exact ⟨up w, has_foV (ElCtors.fo (link_elKinds L R)) h1 (by simpa only [foK] using elK_foK hel), h2⟩

/-- The values that Inox gives a datatype of `kd` are of it for `OfTy`. -/
theorem kdom_ofTy (hO : O.Sound) (hTW : O.TypingWF R.program) (hk : L.kdOk R = true) {s : Id}
    {Us : List Ty} (hd : L.kdom s Us = true) {vars : List Binding} {v : Value}
    (h : O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true) :
    OfTy R.ctors R.sorts (.ADTType s Us) v := by
  have := kind_ofTy (K := (L.sig R).cmap) (nm := L.nm) hO hTW (kindsA_link hk) _ s Us (.Env [] vars) v
    (by simpa only [env_types, resolve_all_empty hO] using hd) (Nat.lt_succ_self _) h
  simpa only [env_types, resolve_all_empty hO] using this

/-- The values that Inox gives the datatypes of the instances of a link are of them for `OfTy`. -/
theorem LinkInsts.ofTy {ds : Insts} (h : LinkInsts L R ds) (hO : O.Sound) (hTW : O.TypingWF R.program)
    (ht : ∀ s, ds s = true → tcvTy R.sorts (tcvSorts R.ctors R.sorts) (.ADTType s []) = true)
    {s : Id} {Us : List Ty} {e : LK} (he : ekOf L.τ ds (.ADTType s Us) = some e)
    {vars : List Binding} {v : Value}
    (hv : O.has_type R.program (.Env [] vars) v (.ADTType s Us) = true) :
    OfTy R.ctors R.sorts (.ADTType s Us) v := by
  simp only [ekOf, h.rich] at he
  split at he
  · next hr =>
    obtain ⟨hd, -, hk, -⟩ := richAt_spec (L := L) (R := R) hr
    exact kdom_ofTy hO hTW hk hd hv
  · split at he <;> cases he
    next hs =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hs
    obtain ⟨rfl, hs⟩ := hs
    exact ofTy_of_typed hO hTW
      (show tcvTy R.sorts (tcvSorts R.ctors R.sorts) (erase (.ADTType s [])) = true by
        simpa [erase, erase_all] using ht s hs) hv

end

end Inox.Joined
