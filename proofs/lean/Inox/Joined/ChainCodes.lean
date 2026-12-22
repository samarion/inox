/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTREval
import Inox.QEquiv
import Inox.EquivSymm
import Inox.Countable


/-!
# Codes by chains of the typed relation (option 1, groundwork)

Upstream codes integer and Boolean closures by the equivalence closure of "alike either way"
(`ASame`, `Gen`). Lifted to any types: one step relates values related by `TR` at their type both
ways, each related to itself (`CStep`); a class is a chain of steps (`CSame`). The property codes
need: function values of one class, applied to arguments of one class position by position, have
results of one class (`csame_apply`). Along the chain of the functions the arguments stay fixed
(`csame_apply_fun`); along the chains of the arguments the function stays fixed, which it can
since it is related to itself (`csame_apply_args`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.Classes

/-- The code of a value: an even integer, by `valueCode`, an injection of the values into the
integers. -/
noncomputable def vcode (v : Value) : Int := 2 * Inox.Countable.valueCode v

theorem vcode_inj {v u : Value} (h : vcode v = vcode u) : v = u :=
  Inox.Countable.valueCode_inj (by simp only [vcode] at h; omega)

variable {O : Oracle} {P : Program}

/-- Lists related position by position at the types `Ts`. -/
def RelTs (R : Ty → Value → Value → Prop) : List Ty → List Value → List Value → Prop
  | [], [], [] => True
  | T :: Ts, x :: xs, y :: ys => R T x y ∧ RelTs R Ts xs ys
  | _, _, _ => False

/-! ## Applications of equivalent values -/

/-- Evaluation doesn't read which closures the oracle admits. -/
def withAdmits (O : Oracle) (a : Program → Ty → Value → Bool) : Oracle := { O with admits := a }

set_option smartUnfolding false in
theorem apply_withAdmits (a : Program → Ty → Value → Bool) :
    apply (withAdmits O a) = apply O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem call_withAdmits (a : Program → Ty → Value → Bool) :
    call (withAdmits O a) = call O := by
  with_unfolding_all rfl

/-- Equivalent function values give equivalent results at equivalent arguments, with an oracle
that answers equivalent questions alike. -/
theorem apply_ev (hO : O.SoundRest) {P' : Program} (hT : O.TypingWF P') {gd : Bool} {n : Int}
    {f g : Value} {xs ys : List Value} (hf : Inox.Equivalent.EV f g)
    (hx : Inox.Equivalent.EVs xs ys) :
    Inox.Equivalent.RR Inox.Equivalent.EV (apply O P gd n f xs) (apply O P gd n g ys) := by
  have hO' : (withAdmits O Oracle.base.admits).SoundRest :=
    { value_eq := fun P n a b => by rw [call_withAdmits]; exact hO.value_eq P n a b
      values_eq := hO.values_eq, set_contains := hO.set_contains,
      subset := hO.subset, bag_get := hO.bag_get, sub_bag := hO.sub_bag, map_get := hO.map_get,
      same_entries := hO.same_entries, resolve := hO.resolve,
      resolve_params := hO.resolve_params, resolve_all := hO.resolve_all }
  have hR : (withAdmits O Oracle.base.admits).Respects := by
    rw [hO'.eq_base rfl]
    refine Inox.QEquiv.respects_withAnswers Oracle.base_respects fun P env p env2 q hpq => ?_
    exact ⟨hT.respecting (.assumption_holds P env p) (.assumption_holds P env2 q)
        (.inr (.step (.assumption_holds hpq))),
      hT.respecting (.assumption_fails P env p) (.assumption_fails P env2 q)
        (.inr (.step (.assumption_fails hpq)))⟩
  rw [← apply_withAdmits Oracle.base.admits]
  exact (Inox.Equivalent.eqr_iff _ _).1 (Inox.Equivalent.apply_respects hR n hf hx)

/-! ## Steps and classes -/

/-- One step of a class at the type `T`: each related to itself, and related both ways, or
equivalent: the same but for the names of their bound variables and for how their closures bind
type parameters. -/
def CStep (O : Oracle) (P : Program) (T : Ty) (a b : Value) : Prop :=
  TR O P T a a ∧ TR O P T b b ∧ (TR O P T a b ∧ TR O P T b a ∨ Inox.Equivalent.EV a b)

theorem cstep_self {T : Ty} {a : Value} (h : TR O P T a a) : CStep O P T a a := ⟨h, h, .inl ⟨h, h⟩⟩

theorem cstep_symm {T : Ty} {a b : Value} (h : CStep O P T a b) : CStep O P T b a :=
  ⟨h.2.1, h.1, h.2.2.imp And.symm Inox.Equivalent.eqv_symm⟩

/-- Values of one class at the type `T`. -/
abbrev CSame (O : Oracle) (P : Program) (T : Ty) : Value → Value → Prop := Gen (CStep O P T)

theorem csame_self {T : Ty} {a b : Value} (h : CSame O P T a b) : TR O P T a a ∧ TR O P T b b := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- One step of lists of arguments: each related to itself position by position, and related
position by position both ways, or equivalent. -/
def CStepL (O : Oracle) (P : Program) (Ts : List Ty) (xs ys : List Value) : Prop :=
  TRL O P Ts xs xs ∧ TRL O P Ts ys ys ∧
    (TRL O P Ts xs ys ∧ TRL O P Ts ys xs ∨ Inox.Equivalent.EVs xs ys)

theorem cstepL_symm {Ts : List Ty} {xs ys : List Value} (h : CStepL O P Ts xs ys) :
    CStepL O P Ts ys xs :=
  ⟨h.2.1, h.1, h.2.2.imp And.symm Inox.Equivalent.values_symm'⟩

/-- Applications eventually related, with the oracle's fuel lemmas: `tr_apply` at every fuel. -/
theorem tr_apply_all (hO : O.Sound) {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TR O P (.FunctionType Ts U) f g) {xs ys : List Value} (hxy : TRL O P Ts xs ys)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ TR O P U a b := by
  obtain ⟨N, b, hab, hN⟩ := tr_apply (n := n) (fun _ => tr_congr hO.toSoundRest (callMono_of_sound hO) (n - 1)) hfg hxy a ha
  exact ⟨N, b, hN N (Int.le_refl _), hab⟩

/-- Function values of one step, applied to arguments of one step where one of both steps relates
its sides, give results of one class. -/
theorem cstep_apply (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {f g : Value} (hf : CStep O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hs : CStepL O P Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSame O P U a b := by
  -- the function value changed, at fixed arguments
  have fn : ∃ m b, apply O P true m g xs = .Ok b ∧ CStep O P U a b := by
    obtain ⟨h11, h22, h | h⟩ := hf
    · obtain ⟨m, b, hb, hab⟩ := tr_apply_all hO h.1 hs.1 ha
      obtain ⟨m1, a1, ha1, hba⟩ := tr_apply_all hO h.2 hs.1 hb
      obtain ⟨m2, a2, ha2, haa⟩ := tr_apply_all hO h11 hs.1 ha
      obtain ⟨m3, b3, hb3, hbb⟩ := tr_apply_all hO h22 hs.1 hb
      cases apply_ok_unique hO ha ha1
      cases apply_ok_unique hO ha ha2
      cases apply_ok_unique hO hb hb3
      exact ⟨m, b, hb, haa, hbb, .inl ⟨hab, hba⟩⟩
    · obtain ⟨b, hb, hab⟩ :=
        (apply_ev hO.toSoundRest hT h (Inox.Equivalent.values_refl' xs)).ok ha
      obtain ⟨m2, a2, ha2, haa⟩ := tr_apply_all hO h11 hs.1 ha
      obtain ⟨m3, b3, hb3, hbb⟩ := tr_apply_all hO h22 hs.1 hb
      cases apply_ok_unique hO ha ha2
      cases apply_ok_unique hO hb hb3
      exact ⟨n, b, hb, haa, hbb, .inr hab⟩
  obtain ⟨m, b, hb, hab⟩ := fn
  -- the arguments changed, at a fixed function value
  have ar : ∃ m c, apply O P true m g ys = .Ok c ∧ CStep O P U b c := by
    obtain ⟨h11, h22, h | h⟩ := hs
    · obtain ⟨m', c, hc, hbc⟩ := tr_apply_all hO hf.2.1 h.1 hb
      obtain ⟨m1, b1, hb1, hcb⟩ := tr_apply_all hO hf.2.1 h.2 hc
      obtain ⟨m2, b2, hb2, hbb⟩ := tr_apply_all hO hf.2.1 h11 hb
      obtain ⟨m3, c3, hc3, hcc⟩ := tr_apply_all hO hf.2.1 h22 hc
      cases apply_ok_unique hO hb hb1
      cases apply_ok_unique hO hb hb2
      cases apply_ok_unique hO hc hc3
      exact ⟨m', c, hc, hbb, hcc, .inl ⟨hbc, hcb⟩⟩
    · obtain ⟨c, hc, hbc⟩ :=
        (apply_ev hO.toSoundRest hT (Inox.Equivalent.eqv_refl g) h).ok hb
      obtain ⟨m2, b2, hb2, hbb⟩ := tr_apply_all hO hf.2.1 h11 hb
      obtain ⟨m3, c3, hc3, hcc⟩ := tr_apply_all hO hf.2.1 h22 hc
      cases apply_ok_unique hO hb hb2
      cases apply_ok_unique hO hc hc3
      exact ⟨m, c, hc, hbb, hcc, .inr hbc⟩
  obtain ⟨m', c, hc, hbc⟩ := ar
  exact ⟨m', c, hc, .trans (.step hab) (.step hbc)⟩

/-- Along a chain of function values, at fixed arguments related to themselves: results of one
class, both ways. -/
theorem csame_apply_fun (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {xs : List Value} (hxs : TRL O P Ts xs xs) {f g : Value}
    (h : CSame O P (.FunctionType Ts U) f g) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m g xs = .Ok b ∧ CSame O P U a b) ∧
    (∀ n b, apply O P true n g xs = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ CSame O P U a b) := by
  have hs : CStepL O P Ts xs xs := ⟨hxs, hxs, .inl ⟨hxs, hxs⟩⟩
  induction h with
  | step h =>
    refine ⟨fun n a ha => cstep_apply hO hT h hs ha, fun n b hb => ?_⟩
    obtain ⟨m, a, ha, hba⟩ := cstep_apply hO hT (cstep_symm h) hs hb
    exact ⟨m, a, ha, .symm hba⟩
  | symm _ ih =>
    exact ⟨fun n b hb => let ⟨m, a, ha, h⟩ := ih.2 n b hb; ⟨m, a, ha, .symm h⟩,
      fun n a ha => let ⟨m, b, hb, h⟩ := ih.1 n a ha; ⟨m, b, hb, .symm h⟩⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun n a ha => ?_, fun n c hc => ?_⟩
    · obtain ⟨m, b, hb, hab⟩ := ih1.1 n a ha
      obtain ⟨m', c, hc, hbc⟩ := ih2.1 m b hb
      exact ⟨m', c, hc, .trans hab hbc⟩
    · obtain ⟨m, b, hb, hbc⟩ := ih2.2 n c hc
      obtain ⟨m', a, ha, hab⟩ := ih1.2 m b hb
      exact ⟨m', a, ha, .trans hab hbc⟩

/-- A function value related to itself, along a chain of lists of arguments: results of one
class, both ways. -/
theorem csame_apply_args (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {f : Value} (hf : TR O P (.FunctionType Ts U) f f) {xs ys : List Value}
    (h : Gen (CStepL O P Ts) xs ys) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m f ys = .Ok b ∧ CSame O P U a b) ∧
    (∀ n b, apply O P true n f ys = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ CSame O P U a b) := by
  induction h with
  | step h =>
    refine ⟨fun n a ha => cstep_apply hO hT (cstep_self hf) h ha, fun n b hb => ?_⟩
    obtain ⟨m, a, ha, hba⟩ := cstep_apply hO hT (cstep_self hf) (cstepL_symm h) hb
    exact ⟨m, a, ha, .symm hba⟩
  | symm _ ih =>
    exact ⟨fun n b hb => let ⟨m, a, ha, h⟩ := ih.2 n b hb; ⟨m, a, ha, .symm h⟩,
      fun n a ha => let ⟨m, b, hb, h⟩ := ih.1 n a ha; ⟨m, b, hb, .symm h⟩⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun n a ha => ?_, fun n c hc => ?_⟩
    · obtain ⟨m, b, hb, hab⟩ := ih1.1 n a ha
      obtain ⟨m', c, hc, hbc⟩ := ih2.1 m b hb
      exact ⟨m', c, hc, .trans hab hbc⟩
    · obtain ⟨m, b, hb, hbc⟩ := ih2.2 n c hc
      obtain ⟨m', a, ha, hab⟩ := ih1.2 m b hb
      exact ⟨m', a, ha, .trans hab hbc⟩

theorem cstepL_self {Ts : List Ty} {xs : List Value} (h : TRL O P Ts xs xs) :
    Gen (CStepL O P Ts) xs xs := .step ⟨h, h, .inl ⟨h, h⟩⟩

/-- Changing the head of the arguments along a chain. -/
theorem gen_head {T : Ty} {Ts : List Ty} {xs : List Value} (hxs : TRL O P Ts xs xs) {a b : Value}
    (h : CSame O P T a b) : Gen (CStepL O P (T :: Ts)) (a :: xs) (b :: xs) := by
  induction h with
  | step h =>
    exact .step ⟨.cons h.1 hxs, .cons h.2.1 hxs,
      h.2.2.imp (fun h => ⟨.cons h.1 hxs, .cons h.2 hxs⟩) fun h => by
        show equiv_values _ _ = true
        unfold equiv_values
        exact Bool.and_eq_true_iff.mpr ⟨h, Inox.Equivalent.values_refl' xs⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Changing the tail of the arguments along a chain. -/
theorem gen_tail {T : Ty} {Ts : List Ty} {a : Value} (ha : TR O P T a a) {xs ys : List Value}
    (h : Gen (CStepL O P Ts) xs ys) : Gen (CStepL O P (T :: Ts)) (a :: xs) (a :: ys) := by
  induction h with
  | step h =>
    exact .step ⟨.cons ha h.1, .cons ha h.2.1,
      h.2.2.imp (fun h => ⟨.cons ha h.1, .cons ha h.2⟩) fun h => by
        show equiv_values _ _ = true
        unfold equiv_values
        exact Bool.and_eq_true_iff.mpr ⟨Inox.Equivalent.eqv_refl a, h⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem genL_self : ∀ {Ts : List Ty} {xs ys : List Value}, Gen (CStepL O P Ts) xs ys →
    TRL O P Ts xs xs ∧ TRL O P Ts ys ys := by
  intro Ts xs ys h
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Arguments of one class position by position are one chain of lists. -/
theorem gen_of_relTs : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (CSame O P) Ts xs ys →
    Gen (CStepL O P Ts) xs ys
  | [], [], [], _ => .step ⟨.nil, .nil, .inl ⟨.nil, .nil⟩⟩
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by
    have ht := gen_of_relTs t
    exact .trans (gen_head (genL_self ht).1 h) (gen_tail (csame_self h).2 ht)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Codes by classes keep the application graph a function: function values of one class,
applied to arguments of one class position by position, have results of one class. -/
theorem csame_apply (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {f g : Value}
    (hf : CSame O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSame O P U a b := by
  have hg := gen_of_relTs hx
  obtain ⟨m, b, hb, hab⟩ := (csame_apply_fun hO hT (genL_self hg).1 hf).1 n a ha
  obtain ⟨m', c, hc, hbc⟩ := (csame_apply_args hO hT (csame_self hf).2 hg).1 m b hb
  exact ⟨m', c, hc, .trans hab hbc⟩

/-- Closures of a type-checked lambda in environments related both ways, each related to itself,
are one step of a class at their type: four instances of `TR.clo`. -/
theorem cstep_clo {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) (σ : List (Id × Ty))
    {Γ : List (Id × Ty)} {U : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vs1 vs2 : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (h12 : TEnv O P Γ vs1 vs2) (h21 : TEnv O P Γ vs2 vs1) (h11 : TEnv O P Γ vs1 vs1)
    (h22 : TEnv O P Γ vs2 vs2) (hag : TyAgree σ tys) :
    CStep O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) :=
  ⟨.clo GT hGT σ Γ hb h11.1 h11.2.1 h11.2.2 hag, .clo GT hGT σ Γ hb h22.1 h22.2.1 h22.2.2 hag,
    .inl ⟨.clo GT hGT σ Γ hb h12.1 h12.2.1 h12.2.2 hag, .clo GT hGT σ Γ hb h21.1 h21.2.1 h21.2.2 hag⟩⟩

/-! ## Codes by classes, at a type -/

/-- A representative of the class of `v` at the type `T`, the same for every value of the
class. -/
noncomputable def crep (O : Oracle) (P : Program) (T : Ty) (v : Value) : Value :=
  @Classical.epsilon Value ⟨v⟩ (CSame O P T v)

theorem crep_same {T : Ty} {v : Value} (hv : TR O P T v v) : CSame O P T v (crep O P T v) :=
  @Classical.epsilon_spec Value (CSame O P T v) ⟨v, .step (cstep_self hv)⟩

theorem crep_eq {T : Ty} {v w : Value} (h : CSame O P T v w) : crep O P T v = crep O P T w := by
  have : CSame O P T v = CSame O P T w :=
    funext fun _ => propext ⟨fun a => .trans (.symm h) a, fun a => .trans h a⟩
  unfold crep
  rw [this]

open Classical in
/-- The code of a value used at the type `T`: the odd integer of its class where it is related
to itself at `T`, twice the integer of the value (`vcode`) otherwise. -/
noncomputable def chainCode (O : Oracle) (P : Program) (T : Ty) (v : Value) : Int :=
  if TR O P T v v then 2 * Inox.Countable.valueCode (crep O P T v) + 1 else vcode v

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCode_eq {T : Ty} {v w : Value} (h : CSame O P T v w) :
    chainCode O P T v = chainCode O P T w := by
  unfold chainCode
  rw [ite_eq_left (csame_self h).1, ite_eq_left (csame_self h).2, crep_eq h]

/-- Values of one code at `T` are the same value or of one class at `T`. -/
theorem chainCode_inv {T : Ty} {v w : Value} (h : chainCode O P T v = chainCode O P T w) :
    v = w ∨ CSame O P T v w := by
  unfold chainCode at h
  by_cases hv : TR O P T v v <;> by_cases hw : TR O P T w w
  · rw [ite_eq_left hv, ite_eq_left hw] at h
    have hr : crep O P T v = crep O P T w := Inox.Countable.valueCode_inj (by omega)
    exact .inr (.trans (crep_same hv) (hr ▸ .symm (crep_same hw)))
  · rw [ite_eq_left hv, ite_eq_right hw] at h; simp only [vcode] at h; omega
  · rw [ite_eq_right hv, ite_eq_left hw] at h; simp only [vcode] at h; omega
  · rw [ite_eq_right hv, ite_eq_right hw] at h; exact .inl (vcode_inj h)

end Inox.Joined
