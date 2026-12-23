/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Retype
import Inox.Joined.CollParams
import Inox.Joined.TypedEval

/-!
# Lowered values are of the types of the query

What a value of the input is lowered to at the kind `k` is, with the stored types that the type `A`
of the query says (`retype`), a value of `A` where the kinds of the lowering are those of the parts
of `A` (`rk`). The kinds say this of all but the primitive values of kinds that accept any value
(`LK.any`, `LK.prim`), for which the type of the value of the input does. The keys and the values
of a lowered map are only known to be related to some values of the input, so they are of precise
kinds.

- `hasV_retype`: the lowering is of the type.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.Encoded (IsPrim)
open Logos

set_option linter.unusedSectionVars false

/-- The primitive types that Inox and the query have both. -/
def bothPrim : Ty → Bool
  | .IntegerType | .BooleanType | .RealType | .StringType | .BVType _ _ => true
  | _ => false

/-- The type of the elements of a type of sets that may be unknown. -/
def elemO : Option Ty → Option Ty
  | some (.SetType T) => some T
  | _ => none

/-- The types of the components of tuples of a type that may be unknown, of the kinds `ks`. -/
def compsO (ks : List LK) : Option Ty → List (Option Ty)
  | some (.TupleType Ts) => Ts.map some
  | _ => ks.map fun _ => none

mutual
/-- The values of the kind `k`, of the type `T` of the input where it is known, are lowered to values
of the type `A` of the query up to the types that sets, maps and constructions store. `Dk` accepts the
instances of datatypes at the types of the input with the datatypes of the query. -/
def rk (D : List Data) (Dk : Id → Option Ty → Id → Bool) : LK → Option Ty → Ty → Bool
  | .int, _, .IntegerType | .bool, _, .BooleanType | .real, _, .RealType | .str, _, .StringType
  | .code _, _, .IntegerType => true
  | .bv s w, _, .BVType s' w' => s == s' && w == w'
  | .char, _, .BVType s w => !s && w == 16
  | .rm, _, .BVType s w => !s && w == 3
  | .sbv w, _, .BVType s w' => !s && w == w'
  | .fp e m, _, .BVType s w => !s && e + m == w
  | .unit, _, .TupleType Ts => Ts.isEmpty
  | .wrap c, _, .ADTType s [] => wrapOk D c.2 s
  | .data i, T, .ADTType s [] => Dk i T s
  | .tuple ks, T, .TupleType As => rks D Dk ks (compsO ks T) As
  | .mset _ e, T, .SetType A => rk D Dk e (elemO T) A
  | .mmap _ _ k w, _, .MapType A B => rk D Dk k none A && rk D Dk w none B
  | .any, some T, A | .prim, some T, A => bothPrim T && tyBeq T A
  | _, _, _ => false
/-- `rk` position by position. -/
def rks (D : List Data) (Dk : Id → Option Ty → Id → Bool) : List LK → List (Option Ty) → List Ty → Bool
  | [], [], [] => true
  | k :: ks, T :: Ts, A :: As => rk D Dk k T A && rks D Dk ks Ts As
  | _, _, _ => false
end

variable [FunTyping] {O : Oracle} {P : Program} {D : List Data}

/-- `v` is of the type `T` of the input where it is known. -/
def OfO (O : Oracle) (P : Program) (T : Option Ty) (v : Value) : Prop := ∀ U, T = some U → TCV O P U v

theorem ofO_none {v : Value} : OfO O P none v := fun _ h => by cases h

/-- The instances that `Dk` accepts: each of their constructors is one of the datatype of the
query, of fields of `rk`. -/
def RkData (O : Oracle) (P : Program) (D : List Data) (K : CMap) (Dk : Id → Option Ty → Id → Bool) : Prop :=
  ∀ {i : Id} {T : Option Ty} {s : Id}, Dk i T s = true → ∀ {c : Id} {θ : List Ty} {c' : Id} {ks : List LK},
    K c θ = some c' → K.kinds c θ = some (i, ks) →
      ∃ d j fs Os, findCtor D c' = some (d, j, fs) ∧ d.name = s ∧
        rks D Dk ks Os (fs.map Prod.snd) = true ∧
        ∀ {tps : List Ty} {vs : List Value}, vs.length = ks.length → OfO O P T (.ADTV c tps vs) →
          List.Forall₂ (OfO O P) Os vs

theorem valid_chars_all : ∀ {cs : List Int}, valid_chars cs = true → ∀ c ∈ cs, 0 ≤ c ∧ c < 196608
  | [], _, _, h => by cases h
  | c :: cs, h, x, hx => by
    simp only [valid_chars, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact valid_chars_all (by simp only [h]) x hx

theorem hasV_of_base {T : Ty} {v : Value} (hT : bothPrim T = true) (hF : FragTy D T)
    (h : baseV T v = true) : HasV D v T := by
  cases T <;> simp only [bothPrim, Bool.false_eq_true] at hT <;> cases v <;>
    simp only [baseV, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h <;> simp only [HasV]
  · simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at h
    exact rat_of_ok h
  · simp only [value_in_range] at h
    exact valid_chars_all h
  · obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    simp only [value_in_range, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨rfl, rfl, h.1, h.2.1, by rw [← pow2_eq (Int.le_of_lt h.1)]; exact h.2.2⟩

theorem isPrim_base {T : Ty} {v : Value} (hT : bothPrim T = true) (h : baseV T v = true) :
    IsPrim v = true := by
  cases T <;> simp only [bothPrim, Bool.false_eq_true] at hT <;> cases v <;>
    first | rfl | simp only [baseV, Bool.false_eq_true] at h

theorem base_of_prim {T : Ty} {v : Value} (hT : bothPrim T = true) (h : TCV O P T v) :
    baseV T v = true := by
  cases h with
  | base h => exact h
  | _ => simp only [bothPrim, Bool.false_eq_true] at hT

theorem rels_length {R : LK → Value → Value → Prop} : ∀ {ks : List LK} {vs ws : List Value},
    Rels R ks vs ws → vs.length = ks.length ∧ ws.length = ks.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: ks, _ :: vs, _ :: ws, h => by
    obtain ⟨h1, h2⟩ := rels_length (ks := ks) h.2; exact ⟨by simp [h1], by simp [h2]⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

theorem ofO_comps {ks : List LK} {T : Option Ty} {vs : List Value} (hl : vs.length = ks.length)
    (h : OfO O P T (.TupleV vs)) : List.Forall₂ (OfO O P) (compsO ks T) vs := by
  unfold compsO
  split
  · next Ts =>
    obtain ⟨xs, e, h⟩ := tcv_tuple (h _ rfl)
    cases e
    clear hl
    induction Ts generalizing vs with
    | nil => cases h; exact .nil
    | cons T Ts ih =>
      cases h with
      | cons h t => exact .cons (fun U e => by cases e; assumption) (ih (fun U e => by cases e; exact .tuple t) t)
  · clear h
    induction ks generalizing vs with
    | nil => cases vs <;> simp at hl; exact .nil
    | cons k ks ih =>
      cases vs with
      | nil => simp at hl
      | cons v vs => exact .cons ofO_none (ih (by simpa using hl))

theorem entryKeys_mem {a b : Value} : ∀ {es : List MapEntry}, MapEntry.MapEntry a b ∈ es →
    a ∈ entryKeys es
  | [], h => by cases h
  | .MapEntry _ _ :: _, h => by
    simp only [map_keys]
    rcases List.mem_cons.mp h with h | h
    · cases h; exact .head _
    · exact .tail _ (entryKeys_mem h)

variable {K : CMap} {C : Codes} {CT : DCodes} {Dk : Id → Option Ty → Id → Bool}

/-- The components of a lowered value are of their types. -/
theorem hasVs_retypes {R : LK → Value → Value → Prop}
    (ih : ∀ {k T A v w}, rk D Dk k T A = true → FragTy D A → OfO O P T v → R k v w →
      HasV D (retype D A w) A) :
    ∀ {ks : List LK} {Os : List (Option Ty)} {As : List Ty} {vs ws : List Value},
      rks D Dk ks Os As = true → (∀ A ∈ As, FragTy D A) → List.Forall₂ (OfO O P) Os vs →
        Rels R ks vs ws → HasVs D (retypes D As ws) As
  | [], [], [], _, ws, _, _, .nil, h => by
    cases ws with
    | nil => simp only [retypes, HasVs]
    | cons _ _ => exact h.elim
  | k :: ks, T :: Ts, A :: As, _, ws, hr, hF, .cons h1 h2, h => by
    cases ws with
    | nil => exact h.elim
    | cons w ws =>
      simp only [rks, Bool.and_eq_true] at hr
      simp only [retypes, HasVs]
      exact ⟨ih hr.1 (hF A List.mem_cons_self) h1 h.1,
        hasVs_retypes ih hr.2 (fun B hB => hF B (List.mem_cons_of_mem _ hB)) h2 h.2⟩

theorem hasV_retypeN (hD : DataOk D) (hK : RkData O P D K Dk) : ∀ (n : Nat) {k : LK} {T : Option Ty}
    {A : Ty} {v w : Value}, rk D Dk k T A = true → FragTy D A → OfO O P T v → VKn K C CT n k v w →
      HasV D (retype D A w) A
  | 0, _, _, _, _, _, _, _, _, h => h.elim
  | n + 1, k, T, A, v, w, hr, hF, hv, h => by
    have ih := @hasV_retypeN hD hK n
    simp only [VKn] at h
    unfold rk at hr
    split at hr
    · simp only [VKF, AtomR] at h; obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rw [retype_prim rfl]; trivial
    · simp only [VKF, AtomR] at h; obtain ⟨⟨_, rfl⟩, rfl⟩ := h; rw [retype_prim rfl]; trivial
    · simp only [VKF, AtomR] at h; obtain ⟨⟨_, _, rfl, h⟩, rfl⟩ := h
      rw [retype_prim rfl]; exact rat_of_ok h
    · simp only [VKF, AtomR] at h; obtain ⟨⟨_, rfl, h⟩, rfl⟩ := h; rw [retype_prim rfl]; exact h
    · simp only [VKF, AtomR] at h; cases h; rw [retype_prim rfl]; trivial
    · simp only [VKF, AtomR] at h; obtain ⟨⟨_, rfl, h⟩, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq] at hr
      rw [retype_prim rfl]; exact ⟨hr.1, hr.2, by rw [← hr.2]; exact h⟩
    · simp only [VKF, AtomR] at h; obtain ⟨c, rfl, rfl, h⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [retype_prim rfl]; exact ⟨rfl, rfl, h⟩
    · simp only [VKF, AtomR] at h; obtain ⟨c, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [retype_prim rfl]; exact ⟨rfl, rfl, by cases c <;> decide⟩
    · simp only [VKF, AtomR] at h; obtain ⟨c, rfl, rfl, h⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
      obtain ⟨rfl, rfl⟩ := hr
      rw [retype_prim rfl]; exact ⟨rfl, rfl, h⟩
    · simp only [VKF, AtomR] at h; obtain ⟨c, rfl, rfl, h⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hr
      obtain ⟨rfl, rfl⟩ := hr
      simp only [FragTy] at hF
      rw [retype_prim rfl]; exact ⟨rfl, rfl, hF, h.1⟩
    · simp only [VKF, AtomR] at h; obtain ⟨rfl, rfl⟩ := h
      simp only [List.isEmpty_iff] at hr
      subst hr
      simp only [retype, retypes, HasV, HasVs, and_true]; exact hF
    · next c s =>
      simp only [VKF, AtomR] at h; obtain ⟨i, tps, rfl, rfl⟩ := h
      have hw := wrapOk_hasV hr i
      have hw' := hw
      simp only [HasV, true_and] at hw'
      obtain ⟨d, j, fs, hf, -, hs⟩ := hw'
      have e : ∀ s, retype D (.ADTType s []) (.ADTV c.2 tps [.IntV i]) = .ADTV c.2 [] [.IntV i] := fun s => by
        simp only [retype, hf]
        cases hfs : fs.map Prod.snd with
        | nil => simp only [retypes]
        | cons F Fs => cases Fs <;> simp only [retypes, retype_prim (w := .IntV i) rfl]
      rw [e]; exact hw
    · next i T s =>
      simp only [VKF] at h
      cases h with | mk hc hk hs =>
      obtain ⟨d, j, fs, Os, hf, hn, hks, ho⟩ := hK hr hc hk
      simp only [retype, HasV, true_and, hf]
      refine ⟨d, j, fs, rfl, hn, hasVs_retypes ih hks (fun A hA => ?_)
        (ho (rels_length hs).1 hv) hs⟩
      obtain ⟨f, hm, rfl⟩ := List.mem_map.mp hA
      exact hD.fields d (findCtor_spec hf).1 _ (List.mem_of_getElem? (findCtor_spec hf).2) f hm
    · next ks T As =>
      cases v <;> cases w <;> simp only [VKF] at h
      simp only [retype, HasV]
      exact ⟨hF, hasVs_retypes ih hr (fragTy_tuple hF).1 (ofO_comps (rels_length h).1 hv) h⟩
    · next E e T A =>
      cases v <;> cases w <;> simp only [VKF] at h
      have hF' := hF
      simp only [FragTy] at hF
      simp only [retype, HasV, retypeAll_eq]
      refine ⟨erase_frag hF.1, hF, hasVall_iff.mpr fun y hy => ?_⟩
      obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
      obtain ⟨x, hx, r⟩ := h.2 y0 hy0
      refine ih hr hF.1 (fun U hU => ?_) r
      unfold elemO at hU
      split at hU
      · cases hU
        obtain ⟨t, xs, e, tx, -⟩ := tcv_set (hv _ rfl)
        cases e; exact tx x hx
      · cases hU
    · next A' B' k w' _ A B =>
      cases v <;> cases w <;> simp only [VKF] at h
      simp only [Bool.and_eq_true] at hr
      simp only [FragTy] at hF
      simp only [retype, HasV]
      refine ⟨erase_frag hF.1, erase_frag hF.2.1, hF.1, hF.2.1, hF.2.2,
        ih hr.2 hF.2.1 ofO_none h.1, hasEs_iff.mpr fun e he => ?_⟩
      obtain ⟨a, b⟩ := e
      obtain ⟨a0, b0, hm, rfl, rfl⟩ := mem_retypeEs he
      obtain ⟨b1, hb⟩ := h.2.2.2 a0 b0 hm
      obtain ⟨a1, -, ha, -⟩ := h.2.2.1 a0 (entryKeys_mem hm)
      exact ⟨ih hr.1 hF.1 ofO_none ha, ih hr.2 hF.2.1 ofO_none hb⟩
    · next T A =>
      simp only [VKF] at h
      simp only [Bool.and_eq_true] at hr
      obtain rfl := tyBeq_eq _ _ hr.2
      have hb := base_of_prim hr.1 (hv _ rfl)
      have hp := isPrim_base hr.1 hb
      cases h with
      | prim _ => rw [retype_prim hp]; exact hasV_of_base hr.1 hF hb
      | kind hk h =>
        cases n with
        | zero => exact h.elim
        | succ n =>
          rename_i k'
          cases k' <;> simp only [LK.coll, Bool.false_eq_true] at hk <;> cases v <;>
            simp only [IsPrim, Bool.false_eq_true] at hp <;> simp only [VKn, VKF] at h <;> cases h
      | _ => simp only [IsPrim, Bool.false_eq_true] at hp
    · next T A =>
      simp only [VKF, AtomR] at h
      simp only [Bool.and_eq_true] at hr
      obtain rfl := tyBeq_eq _ _ hr.2
      obtain ⟨hp, rfl⟩ := h
      rw [retype_prim hp]; exact hasV_of_base hr.1 hF (base_of_prim hr.1 (hv _ rfl))
    · cases hr

/-- **What a value of the input is lowered to is, with the stored types of `A`, of the type `A`.** -/
theorem hasV_retype (hD : DataOk D) (hK : RkData O P D K Dk) {k : LK} {T : Option Ty} {A : Ty}
    {v w : Value} (hr : rk D Dk k T A = true) (hF : FragTy D A) (hv : OfO O P T v)
    (h : VK K C k v w CT) : HasV D (retype D A w) A := by
  obtain ⟨n, h⟩ := vk_iff_vkw.mp h
  exact hasV_retypeN hD hK n hr hF hv h

end Inox.Joined
