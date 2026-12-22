/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Read
import Inox.Joined.ScopedTyping

/-!
# The shapes that Inox gives values, and the values of type-checked closures

Inox types a function value by the results of its applications to arguments of the types of its
parameters, and of the shapes of these types (`has_shape`). Arguments of either are values of
type-checked closures (`tcv_of_typed`), at types that keep no sets, bags or maps outside of
function types, whose shapes don't tell the types that they are stored with. A value of
type-checked closures has the shape of its type (`has_shape_of_tcv`), at types of these that keep no
function values either.
-/

namespace Inox.Joined

open Inox.Semantics

mutual
/-- The types whose values, given the sorts `E` whose fields are of such types, keep no sets, bags
or maps, and function values only if `fn`, but for what function values capture. -/
def tcvTy (fn : Bool) (ss : List ADTSort) (E : List Id) : Ty → Bool
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .RoundingModeType | .TypeParameter _ => true
  | .BVType _ w => decide (0 < w)
  | .FPType e s => decide (1 ≤ e ∧ 2 ≤ s)
  | .TupleType Ts => tcvTys fn ss E Ts
  | .ADTType s tps => decide (s ∈ E) && (match lookup_sort ss s with
      | .Ok (.Sort _ tparams _ _) => tparams.length == tps.length
      | _ => false) && tcvTys fn ss E tps
  | .FunctionType _ _ | .PiType _ _ => fn
  | .RefinementType _ T _ => tcvTy fn ss E T
  | _ => false
/-- `tcvTy` of each type. -/
def tcvTys (fn : Bool) (ss : List ADTSort) (E : List Id) : List Ty → Bool
  | [] => true
  | T :: Ts => tcvTy fn ss E T && tcvTys fn ss E Ts
end

/-- The fields of every constructor of the sort `s` are of `tcvTy` types, given the sorts `E`. -/
def sortFieldsTcv (fn : Bool) (cs : List Constructor) (ss : List ADTSort) (E : List Id)
    (s : Id) : Bool :=
  cs.all fun
    | .Constructor _ s' fs => s' != s || (param_types fs).all (tcvTy fn ss E)

/-- Removes, `k` times, the sorts of `E` whose fields are not of `tcvTy` types given `E`. -/
def tcvSortsIter (fn : Bool) (cs : List Constructor) (ss : List ADTSort) :
    Nat → List Id → List Id
  | 0, E => E
  | k + 1, E => tcvSortsIter fn cs ss k (E.filter (sortFieldsTcv fn cs ss E))

/-- Sorts whose fields are of `tcvTy` types given these sorts: the greatest such set, computed from
all sorts, and checked. -/
def tcvSorts (fn : Bool) (cs : List Constructor) (ss : List ADTSort) : List Id :=
  let E := tcvSortsIter fn cs ss (ss.length + 1) (ss.map fun | .Sort s _ _ _ => s)
  if E.all (sortFieldsTcv fn cs ss E) then E else []

theorem tcvSorts_fields (fn : Bool) (cs : List Constructor) (ss : List ADTSort) :
    ∀ s ∈ tcvSorts fn cs ss, sortFieldsTcv fn cs ss (tcvSorts fn cs ss) s = true := by
  intro s hs
  unfold tcvSorts at hs ⊢
  dsimp only at hs ⊢
  split
  · next h => exact List.all_eq_true.mp h s (by simpa [h] using hs)
  · next h => simp [h] at hs

section
variable {fn : Bool} {ss : List ADTSort} {E : List Id}

theorem tcvTys_all : ∀ {Ts : List Ty},
    tcvTys fn ss E Ts = true ↔ ∀ T ∈ Ts, tcvTy fn ss E T = true
  | [] => by simp [tcvTys]
  | T :: Ts => by simp [tcvTys, tcvTys_all (Ts := Ts)]

mutual
theorem tcvTy_tsubst {σ : Id → Option Ty} (hσ : ∀ x u, σ x = some u → tcvTy fn ss E u = true) :
    ∀ T, tcvTy fn ss E T = true → tcvTy fn ss E (Inox.Local.tsubst σ T) = true
  | .TypeParameter x, _ => by
    simp only [Inox.Local.tsubst]
    cases h : σ x with
    | none => rfl
    | some u => exact hσ x u h
  | .TupleType Ts, h => by
    simp only [tcvTy] at h; simp only [Inox.Local.tsubst, tcvTy]; exact tcvTys_tsubsts hσ Ts h
  | .ADTType s tps, h => by
    simp only [tcvTy, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubst, tcvTy, Bool.and_eq_true, Inox.Local.tsubsts_length]
    exact ⟨h.1, tcvTys_tsubsts hσ tps h.2⟩
  | .RefinementType _ _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .FunctionType _ _, h | .PiType _ _, h => by simpa only [Inox.Local.tsubst, tcvTy] using h
  | .BVType _ _, h | .FPType _ _, h => by simpa only [Inox.Local.tsubst] using h
  | .IntegerType, _ | .BooleanType, _ | .UnitType, _ | .CharType, _ | .RealType, _
  | .StringType, _ | .RoundingModeType, _ => rfl
  | .PropType, h | .SigmaType _ _, h | .SetType _, h | .BagType _, h | .MapType _ _, h => by
    simp [tcvTy] at h
theorem tcvTys_tsubsts {σ : Id → Option Ty}
    (hσ : ∀ x u, σ x = some u → tcvTy fn ss E u = true) :
    ∀ Ts, tcvTys fn ss E Ts = true → tcvTys fn ss E (Inox.Local.tsubsts σ Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [tcvTys, Bool.and_eq_true] at h
    simp only [Inox.Local.tsubsts, tcvTys, Bool.and_eq_true]
    exact ⟨tcvTy_tsubst hσ T h.1, tcvTys_tsubsts hσ Ts h.2⟩
end

mutual
theorem tcvTy_erase : ∀ {T : Ty}, tcvTy fn ss E T = true → tcvTy fn ss E (erase T) = true
  | .IntegerType, h | .BooleanType, h | .UnitType, h | .CharType, h | .RealType, h
  | .StringType, h | .BVType _ _, h | .FPType _ _, h | .RoundingModeType, h
  | .TypeParameter _, h => by simpa [erase] using h
  | .TupleType Ts, h => by simp only [tcvTy, erase] at h ⊢; exact tcvTys_erase h
  | .ADTType s tps, h => by
    simp only [tcvTy, erase, Bool.and_eq_true, erase_all_len] at h ⊢; exact ⟨h.1, tcvTys_erase h.2⟩
  | .RefinementType _ T _, h => by simp only [tcvTy, erase] at h ⊢; exact tcvTy_erase h
  | .FunctionType _ _, h | .PiType _ _, h => by simpa only [erase, tcvTy] using h
  | .PropType, h | .SigmaType _ _, h | .SetType _, h | .BagType _, h | .MapType _ _, h => by
    simp [tcvTy] at h
theorem tcvTys_erase : ∀ {Ts : List Ty}, tcvTys fn ss E Ts = true →
    tcvTys fn ss E (erase_all Ts) = true
  | [], _ => rfl
  | T :: Ts, h => by
    simp only [tcvTys, Bool.and_eq_true] at h
    simp only [tcvTys, erase_all, Bool.and_eq_true]
    exact ⟨tcvTy_erase h.1, tcvTys_erase h.2⟩
end

theorem lookup_zip_tcvTy : ∀ {tparams : List Id} {tps : List Ty} {x : Id} {u : Ty},
    tcvTys fn ss E tps = true → (tparams.zip tps).lookup x = some u → tcvTy fn ss E u = true
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | y :: ys, t :: ts, x, u, ht, h => by
    simp only [tcvTys, Bool.and_eq_true] at ht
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
theorem fields_bound {fn : Bool} {cs : List Constructor} {ss : List ADTSort} {s c c' s3 : Id}
    {args : List Ty} {tenv : List TypeBinding} {fs : List Param} {tparams : List Id}
    {inv eqf : Option Id}
    (hc : lookup_ctor cs c = .Ok (.Constructor c' s fs))
    (hs : lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf))
    (hT : tcvTy fn ss (tcvSorts fn cs ss)
      (erase (Intended.resolveT tenv (.ADTType s args))) = true) :
    ∃ Fs, ctorTys cs ss s (erase_all (Intended.resolveA tenv args)) c = some Fs ∧
      erase_all (Intended.resolveA (bind_types tparams args tenv) (param_types fs)) =
        erase_all Fs ∧
      ∀ T ∈ param_types fs, tcvTy fn ss (tcvSorts fn cs ss)
        (erase (Intended.resolveT (bind_types tparams args tenv) T)) = true := by
  simp only [Intended.resolveT, erase, tcvTy, hs, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hT
  obtain ⟨⟨hE, hl⟩, ha⟩ := hT
  have hag := tyAgree_bind (tyAgree_tysOf tenv) tparams args
  rw [← tyAgree_map (tyAgree_tysOf tenv)] at hag
  refine ⟨_, by simp only [ctorTys, hc, hs, hl, beq_self_eq_true, Bool.and_self, ite_true],
    tyAgree_map hag _, fun T hm => ?_⟩
  rw [tyAgree_erase hag T]
  refine tcvTy_erase (tcvTy_tsubst (fun x u h => lookup_zip_tcvTy ha h) _ (tcvTy_erase ?_))
  have := List.all_eq_true.mp (tcvSorts_fields fn cs ss s hE) _ (lookup_ctor_mem' hc)
  simp only [bne_self_eq_false, Bool.false_or, List.all_eq_true] at this
  exact this T hm

theorem lookup_ctor_name {cs : List Constructor} {c c' s : Id} {fs : List Param}
    (h : lookup_ctor cs c = .Ok (.Constructor c' s fs)) : c' = c := by
  obtain ⟨_, _, _, he⟩ := Inox.Simplified.lookup_ctor_mem h
  cases he; rfl

/-- A primitive value that Inox gives a type of `tcvTy` is a value of it (`baseV`). -/
theorem baseV_of_prim {fn : Bool} {ss : List ADTSort} {E : List Id} {T : Ty} {v : Value}
    (hT : tcvTy fn ss E T = true) (h : prim_has_type v T = true) : baseV T v = true := by
  cases T <;> cases v <;> simp only [prim_has_type, Bool.false_eq_true] at h <;>
    simp only [baseV, value_in_range, fp_bits_ok, fp_format, tcvTy, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at h hT ⊢
  all_goals first
    | exact h
    | (obtain ⟨⟨rfl, rfl⟩, h⟩ := h; first
        | exact ⟨⟨rfl, rfl⟩, hT, h⟩
        | exact ⟨⟨rfl, rfl⟩, ⟨hT, h.1⟩, h.2.symm⟩)

/-- The definition of the shape of a value consults the answers only positively. -/
theorem rhs_has_shape_mono {O : Oracle} {qa qa' : Question → Bool}
    (hm : ∀ r, qa r = true → qa' r = true) (n : Nat) :
    ∀ {P : Program} {env : Env} {v : Value} {t : Ty}, sizeOf env + sizeOf t < n →
      O.rhsWith qa (.has_shape P env v t) = true →
      O.rhsWith qa' (.has_shape P env v t) = true := by
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
  intro P env v t hn h
  cases t
  case TypeParameter x =>
    cases hl : lookup_type (env_types env) x with
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      rw [Oracle.rhsWith_hs_tparam _ hl] at h ⊢
      exact ih (by have := Oracle.tparam_sizeOf hl; omega) h
    | none => rw [Oracle.rhsWith_hs_tparam_none _ hl] at h ⊢; exact h
  all_goals simp only [Oracle.rhsWith] at h ⊢
  all_goals (try exact h)
  all_goals (repeat' split) <;> simp_all [Bool.and_eq_true, decide_eq_true_eq]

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

theorem open_shape (hTW : O.TypingWF Q) : ∀ {env : Env} {v : Value} {T : Ty},
    openAns O (.has_shape P env v T) = true →
      O.rhsWith (openAns O) (.has_shape P env v T) = true := fun h =>
  openAns_rhs hTW (fun _ _ hm h => rhs_has_shape_mono hm _ (Nat.lt_succ_self _) h) h

theorem open_type (hTW : O.TypingWF Q) : ∀ {env : Env} {v : Value} {T : Ty},
    openAns O (.has_type P env v T) = true →
      O.rhsWith (openAns O) (.has_type P env v T) = true := fun h =>
  openAns_rhs hTW (fun _ _ hm h => Oracle.rhs_has_type_mono (fun r _ => hm r) h) h

theorem open_shapes (hTW : O.TypingWF Q) {env : Env} {vs : List Value} {Ts : List Ty}
    (h : openAns O (.have_shapes P env vs Ts) = true) :
    O.rhsWith (openAns O) (.have_shapes P env vs Ts) = true :=
  openAns_rhs hTW (fun qa qa' hm h => by
    simp only [Oracle.rhsWith] at h ⊢
    (repeat' split) <;> simp_all) h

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

/-- The definition of the shape or of the type of a value holds with the answers `openAns`. -/
def OpenTyped (O : Oracle) (P : Program) (env : Env) (v : Value) (T : Ty) : Prop :=
  O.rhsWith (openAns O) (.has_shape P env v T) = true ∨
    O.rhsWith (openAns O) (.has_type P env v T) = true

theorem tcvl_of_shapes {O : Oracle} {P : Program} (hTW : O.TypingWF P)
    {tenv : List TypeBinding} {env : Env} : ∀ {xs : List Value} {Ts : List Ty},
      (∀ x ∈ xs, ∀ T ∈ Ts, openAns O (.has_shape P env x T) = true →
        TCV O P (erase (Intended.resolveT tenv T)) x) →
      openAns O (.have_shapes P env xs Ts) = true →
        TCVL O P (erase_all (Intended.resolveA tenv Ts)) xs
  | [], [], _, _ => by simp only [Intended.resolveA, erase_all]; exact .nil
  | [], _ :: _, _, h | _ :: _, [], _, h => by
    replace h := open_shapes hTW h
    simp only [Oracle.rhsWith] at h; cases h
  | x :: xs, T :: Ts, ih, h => by
    replace h := open_shapes hTW h
    simp only [Oracle.rhsWith] at h
    simp only [Bool.and_eq_true] at h
    simp only [Intended.resolveA, erase_all]
    exact .cons (ih x (.head _) T (.head _) h.1)
      (tcvl_of_shapes hTW (fun y hy U hU => ih y (.tail _ hy) U (.tail _ hU)) h.2)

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

/-- The values that Inox gives a type of `tcvTy` that keeps no sets, bags or maps outside of
function types, or its shape, are values of type-checked closures of it. -/
theorem tcv_of_typed {O : Oracle} (hO : O.Sound) {fs : List FunDef} {cs : List Constructor}
    {ss : List ADTSort} {is : List Interpretation} {eqs : FunctionEquality} {ft : FunctionTypes}
    (hTW : O.TypingWF (.Program fs cs ss is eqs ft)) (v : Value) (tenv : List TypeBinding)
    (T : Ty) (vars : List Binding)
    (hT : tcvTy true ss (tcvSorts true cs ss)
      (erase (Intended.resolveT tenv T)) = true)
    (h : OpenTyped O (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) :
    TCV O (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)) v := by
  have prim : ∀ T, prim_has_type v T = true → tcvTy true ss (tcvSorts true cs ss) T =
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
    rcases h with h | h
    · simp only [Oracle.rhsWith] at h; exact h
    · simp only [Oracle.rhsWith] at h; exact h
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      rw [resolveT_tp_none hl]
      have : ∃ i, v = .GenericV x i := by
        rcases h with h | h
        · rw [Oracle.rhsWith_hs_tparam_none _ (by simpa only [env_types] using hl)] at h
          cases v <;> simp at h; subst h; exact ⟨_, rfl⟩
        · rw [Oracle.rhsWith_tparam_none _ (by simpa only [env_types] using hl)] at h
          cases v <;> simp at h; subst h; exact ⟨_, rfl⟩
      obtain ⟨i, rfl⟩ := this
      exact .base (by simp [baseV, erase])
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have hsz := Intended.lookup_type_size hl
      rw [resolveT_tp_some hl] at hT ⊢
      refine tcv_of_typed hO hTW v uenv u [] hT ?_
      rcases h with h | h
      · rw [Oracle.rhsWith_hs_tparam _ (by simpa only [env_types] using hl)] at h; exact .inl h
      · rw [Oracle.rhsWith_tparam _ (by simpa only [env_types] using hl)] at h; exact .inr h
  | TupleType Ts =>
    simp only [Intended.resolveT, erase, tcvTy] at hT ⊢
    have hT' : ∀ T ∈ Ts, tcvTy true ss (tcvSorts true cs ss)
        (erase (Intended.resolveT tenv T)) = true := fun T hm => tcvTys_all.mp hT _ (mem_resolve hm)
    rcases h with h | h
    · simp only [Oracle.rhsWith] at h
      cases v <;> simp at h
      rename_i xs
      exact .tuple (tcvl_of_shapes hTW (fun x hx T hm hs =>
        have := List.sizeOf_lt_of_mem hx
        tcv_of_typed hO hTW x tenv T vars (hT' T hm) (.inl (open_shape hTW hs))) h)
    · simp only [Oracle.rhsWith] at h
      cases v <;> simp at h
      rename_i xs
      exact .tuple (tcvl_of_types hTW (fun x hx T hm hs =>
        have := List.sizeOf_lt_of_mem hx
        tcv_of_typed hO hTW x tenv T vars (hT' T hm) (.inr (open_type hTW hs))) h)
  | ADTType s args =>
    have key : ∃ c xs c' s3 fs' tparams inv eqf, v = .ADTV c (erase_all
        (Intended.resolveA tenv args)) xs ∧ lookup_ctor cs c = .Ok (.Constructor c' s fs') ∧
        lookup_sort ss s = .Ok (.Sort s3 tparams inv eqf) ∧
        (openAns O (.have_shapes (.Program fs cs ss is eqs ft)
          (.Env (bind_types tparams args tenv) []) xs (param_types fs')) = true ∨
        openAns O (.params_have_types (.Program fs cs ss is eqs ft)
          (.Env (bind_types tparams args tenv) []) xs fs') = true) := by
      rcases h with h | h
      · simp only [Oracle.rhsWith] at h
        cases v <;> simp only [Bool.false_eq_true] at h
        split at h <;> try cases h
        split at h <;> try cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
        obtain ⟨⟨rfl, ht⟩, h⟩ := h
        have ht := @of_decide_eq_true _ (@instDecidableEqList _
          (fun a b => Classical.propDecidable (a = b)) _ _) ht
        rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
        subst ht
        exact ⟨_, _, _, _, _, _, _, _, rfl, by assumption, by assumption, .inl h⟩
      · simp only [Oracle.rhsWith] at h
        cases v <;> simp only [Bool.false_eq_true] at h
        split at h <;> try cases h
        split at h <;> try cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, env_types] at h
        obtain ⟨⟨rfl, ht⟩, h, -⟩ := h
        have ht := @of_decide_eq_true _ (@instDecidableEqList _
          (fun a b => Classical.propDecidable (a = b)) _ _) ht
        rw [Intended.soundRest_resolve_all_eq hO.toSoundRest] at ht
        subst ht
        exact ⟨_, _, _, _, _, _, _, _, rfl, by assumption, by assumption, .inr h⟩
    obtain ⟨c, xs, c', s3, fs', tparams, inv, eqf, rfl, hc, hs, h⟩ := key
    obtain ⟨Fs, hF, he, hTs⟩ := fields_bound hc hs hT
    simp only [Intended.resolveT, erase]
    refine .adt hF ?_ rfl
    rw [← he]
    rcases h with h | h
    · exact tcvl_of_shapes hTW (fun x hx T hm hs =>
        have := List.sizeOf_lt_of_mem hx
        tcv_of_typed hO hTW x _ T [] (hTs T hm) (.inl (open_shape hTW hs))) h
    · exact tcvl_of_params hTW (fun x hx T hm vars' hs =>
        have := List.sizeOf_lt_of_mem hx
        tcv_of_typed hO hTW x _ T vars' (hTs T hm) (.inr (open_type hTW hs))) h
  | RefinementType y U p =>
    simp only [Intended.resolveT, erase] at hT ⊢
    refine tcv_of_typed hO hTW v tenv U vars hT ?_
    rcases h with h | h
    · simp only [Oracle.rhsWith] at h; exact .inl (open_shape hTW h)
    · simp only [Oracle.rhsWith] at h
      simp only [Bool.and_eq_true] at h; exact .inr (open_type hTW h.1)
  | FunctionType As U =>
    rcases h with h | h
    · simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
      exact fnc _ h.1 ⟨_, _, _, rfl⟩
    · simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
      exact fnc _ h.2.2 ⟨_, _, _, rfl⟩
  | SetType _ | BagType _ | MapType _ _ | PropType =>
    simp [Intended.resolveT, erase, tcvTy] at hT
  | SigmaType ps U =>
    simp only [Intended.resolveT, erase, tcvTy] at hT ⊢
    have hT' := tcvTys_all.mp hT
    rcases h with h | h
    · simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true] at h
      rename_i xs
      simp only [env_types, env_vars, Intended.soundRest_resolve_eq hO.toSoundRest,
        Intended.soundRest_resolve_params_eq hO.toSoundRest] at h
      have hE : erase_all (append_types (erase_params (Intended.resolveP tenv ps))
          [erase (Intended.resolveT tenv U)]) = append_types
            (erase_params (Intended.resolveP tenv ps)) [erase (Intended.resolveT tenv U)] := by
        rw [append_erase_params, erase_all_erase_params]
      have := tcvl_of_shapes hTW (tenv := []) (fun x hx T hm hs =>
        have := List.sizeOf_lt_of_mem hx
        tcv_of_typed hO hTW x [] T vars (by
          rw [QEquiv.resolveT_nil]; exact tcvTy_erase (hT' T hm)) (.inl (open_shape hTW hs))) h
      rw [QEquiv.resolveA_nil, hE] at this
      exact .tuple this
    · simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true] at h
      rename_i xs
      exact .tuple (tcvl_of_sigma hTW (fun x hx T hm vars' hs =>
        have := List.sizeOf_lt_of_mem hx
        tcv_of_typed hO hTW x tenv T vars' (by
          rcases hm with hm | rfl
          · exact hT' _ (mem_append_l _ (mem_resolveP hm))
          · exact hT' _ (mem_append_r (.head _) _)) (.inr (open_type hTW hs))) h)
  | _ =>
    rcases h with h | h
    · simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
      exact fnc _ h.1 ⟨_, _, _, rfl⟩
    · simp only [Oracle.rhsWith] at h
      cases v <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
      exact fnc _ h.2.2 ⟨_, _, _, rfl⟩
termination_by (sizeOf v, sizeOf tenv, sizeOf T)

/-! ## The shapes of values of type-checked closures -/

theorem prim_of_baseV {T : Ty} {v : Value} (hT : ∀ a, T ≠ .TypeParameter a)
    (h : baseV T v = true) : prim_has_type v T = true := by
  cases T <;> cases v <;> simp only [baseV, Bool.false_eq_true] at h <;>
    simp only [prim_has_type]
  all_goals first
    | exact h
    | exact absurd rfl (hT _)
    | (simp only [value_in_range, fp_bits_ok, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at h ⊢
       obtain ⟨⟨rfl, rfl⟩, h⟩ := h; first
        | exact ⟨⟨rfl, rfl⟩, h.2⟩
        | exact ⟨⟨rfl, rfl⟩, h.1.2, h.2.symm⟩)

theorem det_shapes_of_tcvl {O : Oracle} {P : Program} {tenv : List TypeBinding} {env : Env} :
    ∀ {xs : List Value} {Ts : List Ty},
      (∀ x ∈ xs, ∀ T ∈ Ts, TCV O P (erase (Intended.resolveT tenv T)) x →
        O.Det (.has_shape P env x T) true) →
      TCVL O P (erase_all (Intended.resolveA tenv Ts)) xs → O.Det (.have_shapes P env xs Ts) true
  | xs, [], _, h => by
    simp only [Intended.resolveA, erase_all] at h; cases h; exact Oracle.Det.shapes_nil
  | xs, T :: Ts, ih, h => by
    simp only [Intended.resolveA, erase_all] at h
    cases h with
    | cons h hs =>
      exact Oracle.Det.shapes_cons (ih _ (.head _) T (.head _) h)
        (det_shapes_of_tcvl (fun y hy U hU => ih y (.tail _ hy) U (.tail _ hU)) hs)

/-- A value of type-checked closures of a type of `tcvTy` that keeps no function values is of its
shape. -/
theorem det_has_shape_of_tcv {O : Oracle} (hO : O.Sound) {fs : List FunDef}
    {cs : List Constructor} {ss : List ADTSort} {is : List Interpretation}
    {eqs : FunctionEquality} {ft : FunctionTypes} (v : Value) (tenv : List TypeBinding) (T : Ty)
    (vars : List Binding)
    (hT : tcvTy false ss (tcvSorts false cs ss) (erase (Intended.resolveT tenv T)) = true)
    (h : TCV O (.Program fs cs ss is eqs ft) (erase (Intended.resolveT tenv T)) v) :
    O.Det (.has_shape (.Program fs cs ss is eqs ft) (.Env tenv vars) v T) true := by
  cases T with
  | IntegerType | BooleanType | UnitType | CharType | RealType | StringType | RoundingModeType
  | BVType _ _ | FPType _ _ =>
    simp only [Intended.resolveT, erase] at h
    cases h with
    | base h =>
    have h := prim_of_baseV (by rintro a ⟨⟩) h
    exact Oracle.Det.leaf fun _ _ => by simp only [Oracle.rhsWith]; exact h
  | TypeParameter x =>
    cases hl : lookup_type tenv x with
    | none =>
      rw [resolveT_tp_none hl] at h
      cases h with
      | base h =>
      cases v <;> simp [baseV] at h
      exact Oracle.Det.leaf fun _ _ => by
        simp only [Oracle.rhsWith, env_types]; split <;> simp_all
    | some b =>
      obtain ⟨y, u, uenv⟩ := b
      have hsz := Intended.lookup_type_size hl
      rw [resolveT_tp_some hl] at hT h
      exact Oracle.Det.hs_tparam (by simpa only [env_types] using hl)
        (det_has_shape_of_tcv hO v uenv u [] hT h)
  | TupleType Ts =>
    simp only [Intended.resolveT, erase, tcvTy] at hT h
    cases h with
    | base h => simp [baseV] at h
    | @tuple _ xs h =>
    have hd := det_shapes_of_tcvl (env := .Env tenv vars) (fun x hx T hm hs =>
      have := List.sizeOf_lt_of_mem hx
      det_has_shape_of_tcv hO x tenv T vars (tcvTys_all.mp hT _ (mem_resolve hm)) hs) h
    exact Oracle.Det.step fun qa hqa => by simp only [Oracle.rhsWith, hqa _ _ hd]
  | ADTType s args =>
    simp only [Intended.resolveT, erase] at h
    cases h with
    | base h => simp [baseV] at h
    | @adt _ _ c t xs Fs hF h hta =>
    subst hta
    have hF' := hF
    unfold ctorTys at hF'
    split at hF' <;> try cases hF'
    next c' s' fs' s3 tparams inv eqf hc hs =>
    split at hF' <;> cases hF'
    next hl =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hl
    obtain ⟨rfl, -⟩ := hl
    obtain ⟨Fs', hF2, he, hTs⟩ := fields_bound hc hs hT
    obtain rfl := Option.some.inj (hF2.symm.trans hF)
    rw [← he] at h
    exact Oracle.Det.hs_adt hc hs (by
        simp only [env_types, Intended.soundRest_resolve_all_eq hO.toSoundRest])
      (det_shapes_of_tcvl (fun x hx T hm hs =>
        have := List.sizeOf_lt_of_mem hx
        det_has_shape_of_tcv hO x _ T [] (hTs T hm) hs) h)
  | RefinementType y U p =>
    simp only [Intended.resolveT, erase] at hT h
    exact Oracle.Det.hs_ref (det_has_shape_of_tcv hO v tenv U vars hT h)
  | SigmaType ps U =>
    simp only [Intended.resolveT, erase, tcvTy] at hT h
    cases h with
    | base h => simp [baseV] at h
    | @tuple _ xs h =>
    have hE : erase_all (append_types (erase_params (Intended.resolveP tenv ps))
        [erase (Intended.resolveT tenv U)]) = append_types
          (erase_params (Intended.resolveP tenv ps)) [erase (Intended.resolveT tenv U)] := by
      rw [append_erase_params, erase_all_erase_params]
    have hd := det_shapes_of_tcvl (tenv := []) (env := .Env [] vars) (fun x hx T hm hs =>
      have := List.sizeOf_lt_of_mem hx
      det_has_shape_of_tcv hO x [] T vars (by
        rw [QEquiv.resolveT_nil]; exact tcvTy_erase (tcvTys_all.mp hT T hm)) hs)
      (by rw [QEquiv.resolveA_nil, hE]; exact h)
    exact Oracle.Det.step fun qa hqa => by
      simp only [Oracle.rhsWith, env_types, env_vars,
        Intended.soundRest_resolve_eq hO.toSoundRest,
        Intended.soundRest_resolve_params_eq hO.toSoundRest, hqa _ _ hd]
  | _ => simp [Intended.resolveT, erase, tcvTy] at hT
termination_by (sizeOf v, sizeOf tenv, sizeOf T)

mutual
/-- A type without refinements whose values are those of type-checked closures, as Inox types them
where functions are partial (`typed_of_tcv`): of `argTyOk0`, keeping no sets, bags or maps, whose
shapes don't tell the types they are stored with, and tuples and function values of such types. The
parameters of the function values may keep function values at any depth. -/
def typedTy (cs : List Constructor) (ss : List ADTSort) : Ty → Bool
  | .FunctionType Ts U => tcvTys true ss (tcvSorts true cs ss) Ts && typedTy cs ss U
  | .TupleType Ts => typedTys cs ss Ts
  | T => argTyOk0 cs ss T && tcvTy false ss (tcvSorts false cs ss) T
/-- `typedTy` of each type. -/
def typedTys (cs : List Constructor) (ss : List ADTSort) : List Ty → Bool
  | [] => true
  | T :: Ts => typedTy cs ss T && typedTys cs ss Ts
end

end Inox.Joined
