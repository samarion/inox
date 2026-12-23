/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ElemCodes
import Inox.Joined.ForallTyped
import Inox.Joined.GuardRight

/-!
# Typing symbols guard the parameters of every type of elements

A quantifier over a refined type is lowered to one over the sort of this type, guarded by the typing
symbol of the type. Where the type has a kind (`ekOf`), as sets, maps and tuples of any elements do,
nested, a value of the sort that the symbol holds of is what a value of the type is lowered to
(`guardUp_ek`), so the quantifier of the query says no more than that of the input.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Simplified (OfTy OfTys)

/-- A type that has a kind of elements is not one of function values. -/
theorem ekOf_isFnTy {τ : List (Id × Id)} {ds : Insts} :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → isFnTy A = false
  | .RefinementType _ T _, _, h => ekOf_isFnTy (A := T) h
  | .FunctionType _ _, _, h | .PiType _ _, _, h => by simp [ekOf] at h
  | .IntegerType, _, _ | .BooleanType, _, _ | .UnitType, _, _ | .CharType, _, _ | .RealType, _, _
  | .StringType, _, _ | .BVType _ _, _, _ | .FPType _ _, _, _ | .RoundingModeType, _, _
  | .TypeParameter _, _, _ | .TupleType _, _, _ | .SetType _, _, _ | .BagType _, _, _
  | .MapType _ _, _, _ | .ADTType _ _, _, _ | .PropType, _, _ | .SigmaType _ _, _, _ => rfl

section
variable [FunTyping]

mutual
/-- The values of a type of `plainQField S`, which hold no sets and maps, are what `nrm` gives of
them. -/
theorem nrm_plain {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (plainData D S) = true) :
    ∀ (v : Value) (T : Ty), plainQField S T = true → HasV D v T → nrm v = v
  | v, T, hT, h1 => by
    cases T with
    | IntegerType | BooleanType | StringType | BVType =>
      cases v <;> simp [HasV] at h1
      simp [nrm]
    | RealType => cases v <;> simp [HasV] at h1
                  simp [nrm]
    | ADTType s args =>
      cases args with
      | cons _ _ => simp [plainQField] at hT
      | nil =>
      cases v <;> simp [HasV] at h1
      rename_i c tps vs
      obtain ⟨rfl, d, i, fs, hc, hd, hvs⟩ := h1
      simp only [plainQField, List.contains_iff_mem] at hT
      have hp := List.all_eq_true.mp hS s hT
      simp only [plainData] at hp
      split at hp
      · next d0 hd0 =>
        obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
        have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
        subst this
        have hcm := List.mem_of_getElem? (findCtor_spec hc).2
        have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ hcm)
        simp only [nrm, nrms_plain hD hS vs (fs.map Prod.snd) (fun T hT => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
          exact hfs f hf) hvs]
      · cases hp
    | TupleType Ts =>
      cases v <;> simp [HasV] at h1
      rename_i vs
      simp only [plainQField] at hT
      simp only [nrm, nrms_plain hD hS vs Ts (plainQFields_iff.mp hT) h1.2]
    | _ => simp [plainQField] at hT
/-- `nrm_plain` of lists. -/
theorem nrms_plain {D : List Data} (hD : DataOk D) {S : List Id} (hS : S.all (plainData D S) = true) :
    ∀ (vs : List Value) (Ts : List Ty), (∀ T ∈ Ts, plainQField S T = true) → HasVs D vs Ts →
      nrms vs = vs
  | [], _, _, _ => by simp [nrms]
  | v :: vs, T :: Ts, hT, h1 => by
    simp only [HasVs] at h1
    simp only [nrms, nrm_plain hD hS v T (hT T (by simp)) h1.1,
      nrms_plain hD hS vs Ts (fun U hU => hT U (by simp [hU])) h1.2]
  | _ :: _, [], _, h1 => by simp [HasVs] at h1
end

end

variable [FunTyping] [FunCodes]

/-- `GuardUp` of a parameter of a type `T` of elements, where the graph answers its typing symbol by
`typingGS` at the kind of the type: each value of the sort at which the symbol is `true` is what a
value of `T` is lowered to. -/
theorem guardUp_ek {G : Graph} {O : Oracle} (hO : O.Sound) {Ps P : Program} (hTW : O.TypingWF Ps)
    (hTP : O.TypingWF P) {D : List Data} (hD : DataOk D) (hF : FoData D) (hPD : ProgData D P)
    {S : LSig} {C C' : Codes} {Cd : Id → Value → Prop} {CT : DCodes} {cd : Ty → Value → Int}
    {τ τs : List (Id × Id)} {ds : Insts} {dk md : Id → List Ty → Bool} {E : Id → Bool}
    {M : List (Ty × Id)} {ns : List Id}
    (hd : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → ∀ v,
      O.has_type Ps (.Env [] []) v (.ADTType s Us) = true → OfTy (pCs Ps) (pSs Ps) (.ADTType s Us) v)
    (hR : ∀ n, DataRight D S.cmap C CT O P (pCs Ps) (pSs Ps) τ ds md M n)
    (hk0 : ∀ n, DataKey D S.cmap C CT τ ds dk M n)
    (hU : ∀ n, DataUp O P S.cmap C CT τ τs ds dk M n)
    (hE : ElCtors E S.kinds)
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
    (hK : ∀ c tps d tps' c', S.cmap c tps = some c' → S.cmap d tps' = some c' → c = d)
    (hne : ∀ c, sort_equality P c = none)
    (hDt : DataHas cd Cd S.cmap C CT (pCs Ps) (pSs Ps) τ τs M ds)
    (hDV : DataHasV cd S.cmap (pCs Ps) (pSs Ps) D τ τs M ds)
    (hns : fieldDataN ns D = true) {g : Id} {T : Ty} {k : LK} (hk : ekOf τ ds T = some k)
    (hok : ekTyOk D τ τs M T = true) (hm : mapKeysOk τs dk md T = true)
    (hn : fieldTyN ns (lowTy τs M T) = true)
    (hwf : ∀ E w, O.WF (.has_type P E w (lowTy τs M T))) (hcl : closedIn 100 [] T = true)
    (hG : G g = some (typingGS D O Ps S.cmap C' (.Env [] []) k T)) :
    GuardUp G O Ps P S C Cd CT (some g) T (lowTy τs M T) k := by
  have hel : elK E k = true := ekOf_elK hdE hk
  intro E' w
  refine ⟨hwf E' w, fun hwt => ⟨_, ⟨_, hG, rfl⟩, fun hb E0 hE0 => ?_⟩⟩
  have hw : HasV D w (lowTy τs M T) := hasV_of_has_type_k hO hD hns hPD (sizeOf w + 1) w _ E'
    (Nat.lt_succ_self _) hn (ek_frag hF hok) (hwf E' w) hwt
  obtain ⟨v', htr, k2, hlk, v, ht, hvk⟩ :=
    typingGS_true (ekOf_isFnTy hk) (congrArg (fun b => Result.Ok (Value.BoolV b)) hb)
  cases like_eq (noFn_foK (elK_foK hel)) hlk
  have hof := ek_ofTy hO hTW hd hk ht
  have hvw := ek_right hO hTW hD hF (hR _) hk0 (hU _) hE hdE hK hne
    (elLow_of hF hK ⟨E, fun s Us e h => elK_foK (hdE s Us e h), hE.fo⟩ hDt hDV) hk hok hm
    (Nat.lt_succ_self _) hof (vk_elK_codes (C' := C) (CT' := CT) hE hel hvk) htr hw hwt
  refine ⟨v, hTW.not_false (q := .has_type Ps E0 v T) ?_, ek_has hDt hk hof, hvw⟩
  obtain ⟨tys0, vars⟩ := E0
  simp only [env_types] at hE0
  subst hE0
  have := hTW.respecting _ _ (sq_has_type_closed (P := Ps) (v := v) (tys := [])
    (E := []) (E' := vars) hcl)
  simp only [Oracle.answer] at this
  exact this.symm.trans ht

end Inox.Joined
