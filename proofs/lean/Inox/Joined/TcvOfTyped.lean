/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Admissible
import Inox.Joined.ElemTyped
import Inox.Joined.ScopedTyping
import Inox.Joined.TypedEval
import Inox.PrimsDistinct
import Inox.TypingClass

/-!
# The values that Inox gives a type are values of type-checked closures

A value that Inox types, by the definition of `has_type` with any answers that agree with
determination, is a value of type-checked closures (`tcv_of_typed`), at every type but those of
propositions, of invalid sizes, and of datatypes with fields of such types (`tcvTy`).
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The types without propositions and invalid sizes, given the sorts `E` whose fields are of such
types. Where `b` is `false`, their values keep no sets, bags or maps either, but for what function
values capture. -/
def tcvTyC (b : Bool) (ss : List ADTSort) (E : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .TypeParameter _ => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => decide (1 ≤ e ∧ 2 ≤ s)
  | .TupleType Ts => tcvTysC b ss E Ts
  | .ADTType s tps => decide (s ∈ E) && (match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => tparams.length == tps.length
      | _ => false) && tcvTysC b ss E tps
  | .FunctionType _ _ | .PiType _ _ => true
  | .RefinementType _ T _ => tcvTyC b ss E T
  | .SetType T | .BagType T => b && tcvTyC b ss E T
  | .MapType K V => b && (tcvTyC b ss E K && tcvTyC b ss E V)
  | _ => false
/-- `tcvTyC` of each type. -/
def tcvTysC (b : Bool) (ss : List ADTSort) (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => tcvTyC b ss E T && tcvTysC b ss E Ts
end

/-- The fields of every constructor of the sort `s` are of `tcvTy` types, given the sorts `E`. -/
def sortFieldsTcv (b : Bool) (cs : List Constructor) (ss : List ADTSort) (E : List Id)
    (s : Id) : Bool :=
  cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (tcvTyC b ss E)

/-- Removes, `k` times, the sorts of `E` whose fields are not of `tcvTy` types given `E`. -/
def tcvSortsIter (b : Bool) (cs : List Constructor) (ss : List ADTSort) :
    Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => tcvSortsIter b cs ss k (E.filter (sortFieldsTcv b cs ss E))

/-- Sorts whose fields are of `tcvTy` types given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def tcvSortsC (b : Bool) (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let E := tcvSortsIter b cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
  if E.all (sortFieldsTcv b cs ss E) then E else []

/-- The types whose values, as Inox types them, are of type-checked closures (`tcv_of_typed`). -/
abbrev tcvTy := tcvTyC true

/-- `tcvTy` of each type. -/
abbrev tcvTys := tcvTysC true

/-- The sorts whose fields are of `tcvTy` types. -/
abbrev tcvSorts := tcvSortsC true

theorem tcvSorts_fields (cs : List Constructor) (ss : List ADTSort) :
    ∀ s ∈ tcvSortsC b cs ss, sortFieldsTcv b cs ss (tcvSortsC b cs ss) s = true := by
  intro s hs
  unfold tcvSortsC at hs ⊢
  dsimp only at hs ⊢
  split
  · next h => exact List.all_eq_true.mp h s (by simpa [h] using hs)
  · next h => simp [h] at hs

section
variable {ss : List ADTSort} {E : List Id}

theorem tcvTys_all : ∀ {Ts : List Ty},
    tcvTysC b ss E Ts = true ↔ ∀ T ∈ Ts, tcvTyC b ss E T = true
  | [] => by simp [tcvTysC]
  | T :: Ts => by simp [tcvTysC, tcvTys_all (Ts := Ts)]

mutual
theorem tcvTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → tcvTyC b ss E u = true) :
    ∀ T, tcvTyC b ss E T = true → tcvTyC b ss E (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [tcvTyC] at h; simp only [Inox.Local.tsubst, tcvTyC]; exact tcvTys_tsubsts hσ Ts h
  | .ADTType s tps, h => by
    simp only [tcvTyC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, tcvTyC, Bool.and_eq_true, Inox.Local.tsubsts_length]
    exact ⟨h.1, tcvTys_tsubsts hσ tps h.2⟩
  | .RefinementType _ _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [Inox.Local.tsubst, tcvTyC]
  | .BVType _ _, h | .FPType _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => rfl
  | .PropType, h | .SigmaType _ _, h => by simp [tcvTyC] at h
  | .SetType T, h | .BagType T, h => by
    simp only [tcvTyC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, tcvTyC, Bool.and_eq_true]
    exact ⟨h.1, tcvTy_tsubst hσ T h.2⟩
  | .MapType K V, h => by
    simp only [tcvTyC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, tcvTyC, Bool.and_eq_true]
    exact ⟨h.1, tcvTy_tsubst hσ K h.2.1, tcvTy_tsubst hσ V h.2.2⟩
theorem tcvTys_tsubsts {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → tcvTyC b ss E u = true) :
    ∀ Ts, tcvTysC b ss E Ts = true → tcvTysC b ss E (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [tcvTysC, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, tcvTysC, Bool.and_eq_true]
    exact ⟨tcvTy_tsubst hσ T h.1, tcvTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem tcvTy_erase : ∀ {T : Ty}, tcvTyC b ss E T = true → tcvTyC b ss E (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [tcvTyC, erase] at h ⊢; exact tcvTys_erase h
  | .ADTType s tps, h => by
    simp only [tcvTyC, erase, Bool.and_eq_true, erase_all_len] at h ⊢; exact ⟨h.1, tcvTys_erase h.2⟩
  | .RefinementType _ T _, h => by simp only [tcvTyC, erase] at h ⊢; exact tcvTy_erase h
  | .FunctionType _ _, _ | .PiType _ _, _ => by simp only [erase, tcvTyC]
  | .PropType, h | .SigmaType _ _, h => by simp [tcvTyC] at h
  | .SetType T, h | .BagType T, h => by
    simp only [tcvTyC, erase, Bool.and_eq_true] at h ⊢; exact ⟨h.1, tcvTy_erase h.2⟩
  | .MapType K V, h => by
    simp only [tcvTyC, erase, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, tcvTy_erase h.2.1, tcvTy_erase h.2.2⟩
theorem tcvTys_erase : ∀ {Ts : List Ty}, tcvTysC b ss E Ts = true →
    tcvTysC b ss E (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [tcvTysC, Bool.and_eq_true] at h
    simp only [tcvTysC, erase_all, Bool.and_eq_true]
    exact ⟨tcvTy_erase h.1, tcvTys_erase h.2⟩
end

theorem lookup_zip_tcvTy : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    tcvTysC b ss E tps = true → (tparams.zip tps).lookup x = some u → tcvTyC b ss E u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [tcvTysC, Bool.and_eq_true] at ht
    simp only [List.zip_cons_cons, List.lookup] at h
    split at h
    · cases h; exact ht.1
    · exact lookup_zip_tcvTy ht.2 h

end

theorem mem_resolve {tenv : List TypeBinding} : ∀ {Ts : List Ty} {T : Ty}, T ∈ Ts →
    erase (Intended.resolveT tenv T) ∈ erase_all (Intended.resolveA tenv Ts)
  | _ :: _, _, .head _ => by simp only [Intended.resolveA, erase_all]; exact .head _
  | _ :: _, _, .tail _ h => by
    simp only [Intended.resolveA, erase_all]; exact .tail _ (mem_resolve h)

/-- The types of the fields of a constructor, where the type parameters of its sort are bound to
type arguments: those of `ctorTys`, of `tcvTy` if the type of the value is. -/
theorem fields_bound {cs : List Constructor} {ss : List ADTSort} {s c c' s3 : Id}
    {args : List Ty} {tenv : List TypeBinding} {fs : List Param} {tparams : List Id}
    {inv eqf : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c' s fs))
    (hs : lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf))
    (hT : tcvTyC b ss (tcvSortsC b cs ss)
      (erase (Intended.resolveT tenv (.ADTType s args))) = true) :
    ∃ Fs, ctorTys cs ss s (erase_all (Intended.resolveA tenv args)) c = some Fs ∧
      erase_all (Intended.resolveA (bind_types tparams args tenv) (param_types fs)) =
        erase_all Fs ∧
      ∀ T ∈ param_types fs, tcvTyC b ss (tcvSortsC b cs ss)
        (erase (Intended.resolveT (bind_types tparams args tenv) T)) = true := by
  simp only [Intended.resolveT, erase, tcvTyC, hs, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hT
  obtain ⟨⟨hE, hl⟩, ha⟩ := hT
  have hag := tyAgree_bind (tyAgree_tysOf tenv) tparams args
  rw [← tyAgree_map (tyAgree_tysOf tenv)] at hag
  refine ⟨_, by simp only [ctorTys, hc, hs, hl, beq_self_eq_true, Bool.and_self, ite_true],
    tyAgree_map hag _, fun T hm => ?_⟩
  rw [tyAgree_erase hag T]
  refine tcvTy_erase (tcvTy_tsubst (fun x u h => lookup_zip_tcvTy ha h) _ (tcvTy_erase ?_))
  have := List.all_eq_true.mp (tcvSorts_fields cs ss s hE) _ (lookup_ctor_mem' hc)
  simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
  exact this T hm

theorem lookup_ctor_name {cs : List Constructor} {c c' s : Id} {fs : List Param}
    (h : lookup_ctor cs c = .Ok (.Constructor c' s fs)) : c' = c := by
  obtain ⟨_, _, _, he⟩ := Inox.Simplified.lookup_ctor_mem h
  cases he; rfl

/-- A primitive value that Inox gives a type of `tcvTy` is a value of it (`baseV`). -/
theorem baseV_of_prim {ss : List ADTSort} {E : List Id} {T : Ty} {v : Value}
    (hT : tcvTyC b ss E T = true) (h : prim_has_type v T = true) : baseV T v = true := by
  cases T <;> cases v <;> simp only [prim_has_type, Bool.false_eq_true] at h <;>
    simp only [baseV, value_in_range, fp_bits_ok, fp_format, tcvTyC, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h hT ⊢
  all_goals first
    | exact h
    | (obtain ⟨⟨rfl, rfl⟩, h⟩ := h; first
        | exact ⟨⟨rfl, rfl⟩, hT, h⟩
        | exact ⟨⟨rfl, rfl⟩, ⟨hT, h.1⟩, h.2.symm⟩)

/-- The answers `true` wherever determination doesn't determine `false`. -/
noncomputable def openAns (O : Oracle) (r : Question) : Bool :=
  @decide (¬O.DetC QEquiv.SQ r false) (Classical.propDecidable _)

theorem openAns_of {O : Oracle} {qa : Question → Bool}
    (hqa : O.ConsistentC qa) {q : Question} (h : qa q = true) : openAns O q = true := by
  simp only [openAns, decide_eq_true_eq]
  intro hd
  rw [hqa.2 _ _ hd] at h; cases h

/-- The definition of a question of `openAns`, one that consults the answers only positively, holds
with these answers. -/
theorem openAns_rhs {O : Oracle} {P : Program} (hTW : O.TypingWF P) {q : Question}
    (hm : ∀ qa qa' : Question → Bool, (∀ r, qa r = true → qa' r = true) →
      O.rhsWith qa q = true → O.rhsWith qa' q = true)
    (h : openAns O q = true) : O.rhsWith (openAns O) q = true := by
  simp only [openAns, decide_eq_true_eq] at h
  refine Classical.byContradiction fun hn => h (hTW.step fun qa hqa => ?_)
  cases hr : O.rhsWith qa q
  · rfl
  · exact absurd (hm _ _ (fun r => openAns_of hqa) hr) hn

section
variable {O : Oracle} {P Q : Program}

theorem open_type (hTW : O.TypingWF Q) : ∀ {env : Env} {v : Value} {T : Ty},
    openAns O (.has_type P env v T) = true →
      O.rhsWith (openAns O) (.has_type P env v T) = true := fun h =>
  openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_has_type_mono (fun r _ => hm r) h) h

theorem open_types (hTW : O.TypingWF Q) {env : Env} {vs : List Value} {Ts : List Ty}
    (h : openAns O (.have_types P env vs Ts) = true) :
    O.rhsWith (openAns O) (.have_types P env vs Ts) = true :=
  openAns_rhs hTW (fun _ _ hm h =>
    Oracle.rhs_list_mono (fun r _ => hm r) (.inl ⟨_, _, _, _, rfl⟩) h) h

theorem open_params (hTW : O.TypingWF Q) {env : Env} {vs : List Value} {ps : List Param}
    (h : openAns O (.params_have_types P env vs ps) = true) :
    O.rhsWith (openAns O) (.params_have_types P env vs ps) = true :=
  openAns_rhs hTW (fun _ _ hm h =>
    Oracle.rhs_list_mono (fun r _ => hm r) (.inr (.inl ⟨_, _, _, _, rfl⟩)) h) h

theorem open_sigma (hTW : O.TypingWF Q) {env : Env} {vs : List Value} {ps : List Param} {U : Ty}
    (h : openAns O (.sigma_has_type P env vs ps U) = true) :
    O.rhsWith (openAns O) (.sigma_has_type P env vs ps U) = true :=
  openAns_rhs hTW (fun qa qa' hm h => by
    simp only [Oracle.rhsWith] at h ⊢
    (repeat' split) <;> simp_all) h

end

theorem tcvl_of_types {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {env : Env} : ∀ {xs : List Value} {Ts : List Ty},
      (∀ x ∈ xs, ∀ T ∈ Ts, openAns O (.has_type P env x T) = true →
        TCV O P (erase (Intended.resolveT tenv T)) x) →
      openAns O (.have_types P env xs Ts) = true →
        TCVL O P (erase_all (Intended.resolveA tenv Ts)) xs
  | [], [], _, _ => by simp only [Intended.resolveA, erase_all]; exact .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith] at h; cases h
  | x :: xs, T :: Ts, ih, h => by
    replace h := open_types hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h
    simp only [Intended.resolveA, erase_all]
    exact .cons (ih x (.head _) T (.head _) h.1)
      (tcvl_of_types hTW (fun y hy U hU => ih y (.tail _ hy) U (.tail _ hU)) h.2)

theorem tcvl_of_params {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} : ∀ {xs : List Value} {ps : List Param} {vars : List Binding},
      (∀ x ∈ xs, ∀ T ∈ param_types ps, ∀ vars, openAns O (.has_type P (.Env tenv vars) x T) = true →
        TCV O P (erase (Intended.resolveT tenv T)) x) →
      openAns O (.params_have_types P (.Env tenv vars) xs ps) = true →
        TCVL O P (erase_all (Intended.resolveA tenv (param_types ps))) xs
  | [], [], _, _, _ => by simp only [param_types, Intended.resolveA, erase_all]; exact .nil
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by
    replace h := open_params hTW h
    simp only [Oracle.rhsWith] at h; simp at h
  | x :: xs, .Param y T :: ps, _, ih, h => by
    replace h := open_params hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h
    simp only [param_types, Intended.resolveA, erase_all] at ih ⊢
    exact .cons (ih x (.head _) T (.head _) _ h.1)
      (tcvl_of_params hTW (fun y hy U hU => ih y (.tail _ hy) U (.tail _ hU)) h.2)

theorem tcvl_of_sigma {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {U : Ty} : ∀ {ps : List Param} {xs : List Value}
      {vars : List Binding},
      (∀ x ∈ xs, ∀ T, T ∈ param_types ps ∨ T = U → ∀ vars,
        openAns O (.has_type P (.Env tenv vars) x T) = true →
        TCV O P (erase (Intended.resolveT tenv T)) x) →
      openAns O (.sigma_has_type P (.Env tenv vars) xs ps U) = true →
        TCVL O P (append_types (erase_params (Intended.resolveP tenv ps))
          [erase (Intended.resolveT tenv U)]) xs
  | [], [x], vars, ih, h => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Intended.resolveP, erase_params, append_types]
    exact .cons (ih x (.head _) U (.inr rfl) vars h) .nil
  | [], [], _, _, h | [], _ :: _ :: _, _, _, h | .Param _ _ :: _, [], _, _, h => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith] at h; simp at h
  | .Param y T :: ps, x :: xs, _, ih, h => by
    replace h := open_sigma hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h
    simp only [Intended.resolveP, erase_params, append_types]
    exact .cons (ih x (.head _) T (.inl (.head _)) _ h.1)
      (tcvl_of_sigma hTW (fun y hy V hV => ih y (.tail _ hy) V (hV.imp_left (.tail _))) h.2)

theorem mem_append_l {T : Ty} (B : List Ty) : ∀ {A : List Ty}, T ∈ A → T ∈ append_types A B
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_append_l B h)

theorem mem_append_r {T : Ty} {B : List Ty} (h : T ∈ B) : ∀ A : List Ty, T ∈ append_types A B
  | [] => h
  | _ :: A => .tail _ (mem_append_r h A)

theorem mem_resolveP {tenv : List TypeBinding} : ∀ {ps : List Param} {T : Ty},
    T ∈ param_types ps → erase (Intended.resolveT tenv T) ∈
      erase_params (Intended.resolveP tenv ps)
  | .Param _ _ :: _, _, .head _ => by
    simp only [Intended.resolveP, erase_params]; exact .head _
  | .Param _ _ :: _, _, .tail _ h => by
    simp only [Intended.resolveP, erase_params]; exact .tail _ (mem_resolveP h)

theorem tcv_of_elems {O : Oracle} {P : Program} (hTW : O.TypingWF P) {env : Env} {T T' : Ty} :
    ∀ {xs : List Value}, (∀ x ∈ xs, openAns O (.has_type P env x T) = true → TCV O P T' x) →
      openAns O (.all_have_type P env xs T) = true → ∀ x ∈ xs, TCV O P T' x
  | [], _, _ => by simp
  | x :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    exact List.forall_mem_cons.2 ⟨ih x (.head _) h.1,
      tcv_of_elems hTW (fun y hy => ih y (.tail _ hy)) h.2⟩

theorem tcv_of_bag {O : Oracle} {P : Program} (hTW : O.TypingWF P) {env : Env} {T T' : Ty} :
    ∀ {xs : List BagEntry}, (∀ x k, BagEntry.BagEntry x k ∈ xs →
        openAns O (.has_type P env x T) = true → TCV O P T' x) →
      openAns O (.bag_has_type P env xs T) = true → ∀ x k, BagEntry.BagEntry x k ∈ xs → TCV O P T' x
  | [], _, _ => by simp
  | .BagEntry x j :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    intro y k hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ih x j (.head _) h.1.2
    · exact tcv_of_bag hTW (fun y k hy => ih y k (.tail _ hy)) h.2 y k hm

theorem tcv_of_map {O : Oracle} {P : Program} (hTW : O.TypingWF P) {env : Env} {K V K' V' : Ty} :
    ∀ {xs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ xs →
        (openAns O (.has_type P env k K) = true → TCV O P K' k) ∧
          (openAns O (.has_type P env w V) = true → TCV O P V' w)) →
      openAns O (.map_has_type P env xs K V) = true →
        ∀ k w, MapEntry.MapEntry k w ∈ xs → TCV O P K' k ∧ TCV O P V' w
  | [], _, _ => by simp
  | .MapEntry x y :: xs, ih, h => by
    replace h := openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_list_mono (fun r _ => hm r)
      (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, rfl⟩)))) h) h
    simp only [Oracle.rhsWith, Bool.and_eq_true] at h
    intro k w hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e; exact ⟨(ih x y (.head _)).1 h.1.1, (ih x y (.head _)).2 h.1.2⟩
    · exact tcv_of_map hTW (fun k w hy => ih k w (.tail _ hy)) h.2 k w hm

/-- The values that Inox gives a type of `tcvTyC` are values of type-checked closures of it. -/
theorem tcv_of_typed {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF (.Program fs cs ss is eqs ft)) (v : Value) (tenv : List TypeBinding)
    (T : Ty) (vars : List Binding)
    (hT : tcvTyC b ss (tcvSortsC b cs ss)
      (erase (Intended.resolveT tenv T)) = true)
    (h : O.rhsWith (openAns O) (.has_type (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) = true) :
    TCV O (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)) v := by
  have prim : ∀ T, prim_has_type v T = true → tcvTyC b ss (tcvSortsC b cs ss) T =
      true → TCV O (.Program fs cs ss is eqs ft) T v := fun T h hT => .base (baseV_of_prim hT h)
  have fnc : ∀ t, admitted O (.Program fs cs ss is eqs ft) (O.resolve tenv t) v = true →
      (∃ ps b e, v = .ClosureV ps b e) →
      TCV O (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv t)) v := by
    rintro t h ⟨ps, b, e, rfl⟩
    rw [hTW.admitted, Intended.soundRest_resolve_eq hO.toSoundRest] at h
    exact (tcv_of_admissible hO.toSoundRest h).choose_spec.2
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType
  | BVType _ _ | FPType _ _ =>
    simp only [Intended.resolveT, erase] at hT ⊢
    refine prim _ ?_ hT
    simp only [Oracle.rhsWith] at h; exact h
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      rw [resolveT_tp_none hl]
      have : ∃ i, v = .GenericV x i := by
        rw [Oracle.rhsWith_tparam_none _ (by simpa only [env_types] using hl)] at h
        cases v <;> simp at h; subst h; exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ := this
      exact .base (by simp [baseV, erase])
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have hsz := Intended.lookup_type_size hl
      rw [resolveT_tp_some hl] at hT ⊢
      refine tcv_of_typed hO hTW v uenv u [] hT ?_
      rwa [Oracle.rhsWith_tparam _ (by simpa only [env_types] using hl)] at h
  | TupleType Ts =>
    simp only [Intended.resolveT, erase, tcvTyC] at hT ⊢
    have hT' : ∀ T ∈ Ts, tcvTyC b ss (tcvSortsC b cs ss)
        (erase (Intended.resolveT tenv T)) = true := fun T hm => tcvTys_all.mp hT _ (mem_resolve hm)
    simp only [Oracle.rhsWith] at h
    cases v <;> simp at h
    rename_i xs
    exact .tuple (tcvl_of_types hTW (fun x hx T hm hs =>
      have := List.sizeOf_lt_of_mem hx
      tcv_of_typed hO hTW x tenv T vars (hT' T hm) (open_type hTW hs)) h)
  | ADTType s args =>
    have key : ∃ c xs c' s3 fs' tparams inv eqf, v = .ADTV c (erase_all
        (Intended.resolveA tenv args)) xs ∧ lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
        lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) ∧
        openAns O (.params_have_types (.Program fs cs ss is eqs ft)
          (.Env (bind_types tparams args tenv) []) xs fs') = true := by
      simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true] at h
      split at h <;> try cases h
      split at h <;> try cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
      obtain ⟨⟨rfl, ht⟩, h, -⟩ := h
      have ht := @of_decide_eq_true _ (@instDecidableEqList _
        (fun a b => Classical.propDecidable (a = b)) _ _) ht
      rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
      subst ht
      exact ⟨_, _, _, _, _, _, _, _, rfl, by assumption, by assumption, h⟩
    obtain ⟨c, xs, c', s3, fs', tparams, inv, eqf, rfl, hc, hs, h⟩ := key
    obtain ⟨Fs, hF, he, hTs⟩ := fields_bound hc hs hT
    simp only [Intended.resolveT, erase]
    refine .adt hF ?_ rfl
    rw [← he]
    exact tcvl_of_params hTW (fun x hx T hm vars' hs =>
      have := List.sizeOf_lt_of_mem hx
      tcv_of_typed hO hTW x _ T vars' (hTs T hm) (open_type hTW hs)) h
  | RefinementType y U p =>
    simp only [Intended.resolveT, erase] at hT ⊢
    refine tcv_of_typed hO hTW v tenv U vars hT ?_
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h; exact open_type hTW h.1
  | FunctionType As U =>
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact fnc _ h.2.2 ⟨_, _, _, rfl⟩
  | PropType => simp [Intended.resolveT, erase, tcvTyC] at hT
  | SetType u =>
    simp only [Intended.resolveT, erase, tcvTyC, Bool.and_eq_true] at hT ⊢
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ht, ha, n, hd⟩ := h
    rw [Intended.soundRest_resolve_eq hO.toSoundRest] at ht
    exact .set (tcve_iff.2 (tcv_of_elems hTW (fun x hx hs =>
      have := List.sizeOf_lt_of_mem hx
      tcv_of_typed hO hTW x tenv u vars hT.2 (open_type hTW hs)) ha))
      (by
        simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by rw [erase_erase]; exact ht, prims_distinct_of_values hO.toSoundRest hd⟩)
  | BagType u =>
    simp only [Intended.resolveT, erase, tcvTyC, Bool.and_eq_true] at hT ⊢
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rename_i t xs
    obtain ⟨ht, ha, -⟩ := h
    rw [Intended.soundRest_resolve_eq hO.toSoundRest] at ht
    exact .bag (tcvb_iff.2 (tcv_of_bag hTW (fun x k hx hs =>
      have : sizeOf x < sizeOf (Value.BagV t xs) := by
        have := List.sizeOf_lt_of_mem hx
        simp only [BagEntry.BagEntry.sizeOf_spec, Value.BagV.sizeOf_spec] at this ⊢; omega
      tcv_of_typed hO hTW x tenv u vars hT.2 (open_type hTW hs)) ha))
      (by rw [erase_erase]; exact ht)
  | MapType K V =>
    simp only [Intended.resolveT, erase, tcvTyC, Bool.and_eq_true] at hT ⊢
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rename_i k t xs d
    obtain ⟨⟨hk, ht⟩, hd, hm, n, hn⟩ := h
    rw [Intended.soundRest_resolve_eq hO.toSoundRest] at hk ht
    refine .map (tcvm_iff.2 (tcv_of_map hTW (fun x y hx =>
      have hs := List.sizeOf_lt_of_mem hx
      have : sizeOf x < sizeOf (Value.MapV k t xs d) := by
        simp only [MapEntry.MapEntry.sizeOf_spec, Value.MapV.sizeOf_spec] at hs ⊢; omega
      have : sizeOf y < sizeOf (Value.MapV k t xs d) := by
        simp only [MapEntry.MapEntry.sizeOf_spec, Value.MapV.sizeOf_spec] at hs ⊢; omega
      ⟨fun hs => tcv_of_typed hO hTW x tenv K vars hT.2.1 (open_type hTW hs),
        fun hs => tcv_of_typed hO hTW y tenv V vars hT.2.2 (open_type hTW hs)⟩) hm))
      (tcv_of_typed hO hTW _ tenv V vars hT.2.2 (open_type hTW hd)) ⟨?_, by rw [erase_erase]; exact ht⟩
    simp only [storedOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by rw [erase_erase]; exact hk, prims_distinct_of_values hO.toSoundRest hn⟩
  | SigmaType ps U =>
    simp only [Intended.resolveT, erase, tcvTyC] at hT ⊢
    have hT' := tcvTys_all.mp hT
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true] at h
    rename_i xs
    exact .tuple (tcvl_of_sigma hTW (fun x hx T hm vars' hs =>
      have := List.sizeOf_lt_of_mem hx
      tcv_of_typed hO hTW x tenv T vars' (by
        rcases hm with hm | rfl
        · exact hT' _ (mem_append_l _ (mem_resolveP hm))
        · exact hT' _ (mem_append_r (.head _) _)) (open_type hTW hs)) h)
  | _ =>
    simp only [Oracle.rhsWith] at h
    cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
    exact fnc _ h.2.2 ⟨_, _, _, rfl⟩
termination_by (sizeOf v, sizeOf tenv, sizeOf T)

end Inox.Joined
