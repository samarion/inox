/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTREval
import Inox.QEquiv
import Inox.EquivSymm
import Inox.Countable
import Inox.Extensional
import Inox.MonoWith


/-!
# Codes by chains of the typed relation

One step relates values related by `TR` at their type both
ways, each related to itself, with every oracle of `World` (`CStep`); a class is a chain of steps
(`CSame`). The property codes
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

/-- Environments that give each variable equivalent values. -/
def LookEV (E1 E2 : List Binding) : Prop :=
  ∀ x, Inox.Semantics.equiv_lookup x E1 x E2 = true

theorem lookEV_cons {E1 E2 : List Binding} (h : LookEV E1 E2) (x : Id) {a b : Value}
    (hab : Inox.Equivalent.EV a b) : LookEV (.Binding x a :: E1) (.Binding x b :: E2) := by
  intro y
  have := h y
  rw [Inox.Equivalent.lookup_eq] at this ⊢
  by_cases hy : y = x
  · subst hy; simpa [lookup_var, Inox.Equivalent.lk] using hab
  · simpa only [lookup_var, hy, dite_false] using this

theorem lookEV_refl (E : List Binding) : LookEV E E := fun x =>
  Inox.Equivalent.lookup_refl E x fun v _ => Inox.Equivalent.eqv_refl v

/-- Such environments are related for every match of an expression with itself. -/
theorem LookEV.rel {E1 E2 : List Binding} (h : LookEV E1 E2) {ps : List IdPair}
    (hd : Inox.Equivalent.Diag ps) : Inox.Equivalent.Rel [] ps E1 E2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  cases hd x y (hm _ List.mem_cons_self)
  exact h x

/-- What the classes of `CSame` need of an oracle: that evaluation with it is monotone in the fuel, and
gives equivalent results at equivalent values. A sound oracle is one (`runs_of_sound`), and so is one
of any answers that agree with determination (`runs_withAnswers`), which needn't be sound. -/
structure Runs (O : Oracle) (P : Program) : Prop where
  rest : O.SoundRest
  mono : CallMono O P
  uniq : ∀ {n m : Int} {f : Value} {vs : List Value} {v w : Value},
    apply O P true n f vs = .Ok v → apply O P true m f vs = .Ok w → v = w
  ev : ∀ {n : Int} {f g : Value} {xs ys : List Value}, Inox.Equivalent.EV f g →
    Inox.Equivalent.EVs xs ys →
    Inox.Equivalent.RR Inox.Equivalent.EV (apply O P true n f xs) (apply O P true n g ys)
  eval_ev : ∀ {n : Int} {E1 E2 : List Binding} {e : Expr}, LookEV E1 E2 →
    Inox.Equivalent.RR Inox.Equivalent.EV (eval O P true n (.Env [] E1) e)
      (eval O P true n (.Env [] E2) e)

set_option smartUnfolding false in
theorem eval_withAdmits (a : Program → Ty → Value → Bool) :
    eval (withAdmits O a) = eval O := by
  with_unfolding_all rfl

/-- An oracle of answers that are alike on equivalent questions evaluates as one that answers
alike on equivalent values. -/
theorem respects_answers (hO : O.SoundRest) {qa : Question → Bool}
    (hqa : Respecting QEquiv.SQ qa) :
    ((withAdmits O Oracle.base.admits).withAnswers qa).Respects := by
  have hO' : (withAdmits O Oracle.base.admits).SoundRest :=
    { value_eq := fun P n a b => by rw [call_withAdmits]; exact hO.value_eq P n a b
      values_eq := hO.values_eq, set_contains := hO.set_contains,
      subset := hO.subset, bag_get := hO.bag_get, sub_bag := hO.sub_bag, map_get := hO.map_get,
      same_entries := hO.same_entries, resolve := hO.resolve,
      resolve_params := hO.resolve_params, resolve_all := hO.resolve_all }
  rw [show (withAdmits O Oracle.base.admits).withAnswers qa = Oracle.base.withAnswers qa by
    rw [hO'.eq_base rfl]; rfl]
  exact Inox.QEquiv.respects_withAnswers Oracle.base_respects fun P env p env2 q hpq =>
    ⟨hqa (.assumption_holds P env p) (.assumption_holds P env2 q)
        (.inr (.step (.assumption_holds hpq))),
      hqa (.assumption_fails P env p) (.assumption_fails P env2 q)
        (.inr (.step (.assumption_fails hpq)))⟩

/-- The oracle of answers that agree with determination by class. -/
theorem runs_withAnswers (hO : O.Sound) {qa : Question → Bool} (hqa : O.ConsistentC qa) :
    Runs (O.withAnswers qa) P where
  rest := O.soundRest_withAnswers hO.toSoundRest qa
  mono := fun g _ _ hnm f tps tenv vs => by
    rw [← Inox.QEquiv.call_with_eq]
    exact Inox.BridgeWith.call_mono_all hO hnm f tps tenv vs
  uniq := fun h h' => by
    rw [← Inox.QEquiv.apply_with_eq] at h h'
    exact Inox.BridgeWith.apply_ok_unique hO h h'
  ev := fun {n f g xs ys} hf hx => by
    rw [show apply (O.withAnswers qa) = apply ((withAdmits O Oracle.base.admits).withAnswers qa)
      from (apply_withAdmits (O := O.withAnswers qa) Oracle.base.admits).symm]
    exact (Inox.Equivalent.eqr_iff _ _).1
      (Inox.Equivalent.apply_respects (respects_answers hO.toSoundRest hqa.1) n hf hx)
  eval_ev := fun {n E1 E2 e} h => by
    rw [show eval (O.withAnswers qa) = eval ((withAdmits O Oracle.base.admits).withAnswers qa)
      from (eval_withAdmits (O := O.withAnswers qa) Oracle.base.admits).symm]
    obtain ⟨ps, hp, hd⟩ := Inox.Equivalent.refl_expr (Inox.Equivalent.TEq.self [])
      Inox.Equivalent.Diag.nil e
    exact (Inox.Equivalent.eqr_iff _ _).1 (Inox.Equivalent.eval_respects
      (respects_answers hO.toSoundRest hqa.1) n [] [] hp (h.rel hd))

theorem runs_of_sound (hO : O.Sound) {P' : Program} (hTW : O.TypingWF P') : Runs O P := by
  have := runs_withAnswers (P := P) hO hTW.consistentC
  exact this

/-- Applications eventually related, with the oracle's fuel lemmas: `tr_apply` at every fuel. -/
theorem tr_apply_allR (hO : Runs O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TR O P (.FunctionType Ts U) f g) {xs ys : List Value} (hxy : TRL O P Ts xs ys)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ TR O P U a b := by
  obtain ⟨N, b, hab, hN⟩ := tr_apply (n := n) (fun _ => tr_congr hO.rest hO.mono (n - 1)) hfg hxy a ha
  exact ⟨N, b, hN N (Int.le_refl _), hab⟩

/-- `tr_apply_allR` for a sound oracle. -/
theorem tr_apply_all (hO : O.Sound) {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TR O P (.FunctionType Ts U) f g) {xs ys : List Value} (hxy : TRL O P Ts xs ys)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ TR O P U a b := by
  obtain ⟨N, b, hab, hN⟩ := tr_apply (n := n) (fun _ => tr_congr hO.toSoundRest (callMono_of_sound hO) (n - 1)) hfg hxy a ha
  exact ⟨N, b, hN N (Int.le_refl _), hab⟩

/-! ## Steps with several oracles, and classes -/

variable {Ws : Oracle → Prop}

/-- The value `a` is related to itself at the type `T`, with every oracle of `Ws`. -/
def SelfW (Ws : Oracle → Prop) (P : Program) (T : Ty) (a : Value) : Prop :=
  ∀ W, Ws W → TR W P T a a

/-- One step at the type `T`: each related to itself, and related both ways, with every oracle of
`Ws`, or equivalent: the same but for the names of their bound variables and for how their
closures bind type parameters. -/
def StepW (Ws : Oracle → Prop) (P : Program) (T : Ty) (a b : Value) : Prop :=
  SelfW Ws P T a ∧ SelfW Ws P T b ∧
    ((∀ W, Ws W → TR W P T a b ∧ TR W P T b a) ∨ Inox.Equivalent.EV a b)

theorem stepW_self {T : Ty} {a : Value} (h : SelfW Ws P T a) : StepW Ws P T a a :=
  ⟨h, h, .inl fun W hW => ⟨h W hW, h W hW⟩⟩

theorem stepW_symm {T : Ty} {a b : Value} (h : StepW Ws P T a b) : StepW Ws P T b a :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h W hW => (h W hW).symm) Inox.Equivalent.eqv_symm⟩

/-- Values of one class at the type `T`, with the oracles of `Ws`. -/
abbrev SameW (Ws : Oracle → Prop) (P : Program) (T : Ty) : Value → Value → Prop :=
  Gen (StepW Ws P T)

theorem sameW_self {T : Ty} {a b : Value} (h : SameW Ws P T a b) :
    SelfW Ws P T a ∧ SelfW Ws P T b := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Classes with fewer oracles are coarser. -/
theorem sameW_mono {Ws' : Oracle → Prop} (hs : ∀ W, Ws' W → Ws W) {T : Ty} {a b : Value}
    (h : SameW Ws P T a b) : SameW Ws' P T a b := by
  induction h with
  | step h => exact .step ⟨fun W hW => h.1 W (hs W hW), fun W hW => h.2.1 W (hs W hW),
      h.2.2.imp_left fun h W hW => h W (hs W hW)⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- The arguments `xs` are related to themselves at the types `Ts`, with every oracle of `Ws`. -/
def SelfsW (Ws : Oracle → Prop) (P : Program) (Ts : List Ty) (xs : List Value) : Prop :=
  ∀ W, Ws W → TRL W P Ts xs xs

/-- One step of lists of arguments: each related to itself position by position, and related
position by position both ways, or equivalent. -/
def StepLW (Ws : Oracle → Prop) (P : Program) (Ts : List Ty) (xs ys : List Value) : Prop :=
  SelfsW Ws P Ts xs ∧ SelfsW Ws P Ts ys ∧
    ((∀ W, Ws W → TRL W P Ts xs ys ∧ TRL W P Ts ys xs) ∨ Inox.Equivalent.EVs xs ys)

theorem stepLW_symm {Ts : List Ty} {xs ys : List Value} (h : StepLW Ws P Ts xs ys) :
    StepLW Ws P Ts ys xs :=
  ⟨h.2.1, h.1, h.2.2.imp (fun h W hW => (h W hW).symm) Inox.Equivalent.values_symm'⟩

/-- What steps with the oracles of `Ws` need of them, `O` being one: a result with `O` is one with
each of them. -/
structure Worlds (Ws : Oracle → Prop) (O : Oracle) (P : Program) : Prop where
  mem : Ws O
  runs : ∀ {W : Oracle}, Ws W → Runs W P
  up : ∀ {W : Oracle}, Ws W → ∀ {n : Int} {f : Value} {vs : List Value} {v : Value},
    apply O P true n f vs = .Ok v → apply W P true n f vs = .Ok v

/-- One oracle. -/
theorem worlds_one (hO : Runs O P) : Worlds (· = O) O P := ⟨rfl, fun h => h ▸ hO, fun h => h ▸ id⟩

/-- Function values related both ways, applied to arguments related both ways, have results
related both ways. -/
theorem results_tr (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) (hg : SelfW Ws P (.FunctionType Ts U) g)
    (hfg : ∀ W, Ws W → TR W P (.FunctionType Ts U) f g ∧ TR W P (.FunctionType Ts U) g f)
    {xs ys : List Value} (hx : SelfsW Ws P Ts xs) (hy : SelfsW Ws P Ts ys)
    (hxy : ∀ W, Ws W → TRL W P Ts xs ys ∧ TRL W P Ts ys xs) {n : Int} {a : Value}
    (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ StepW Ws P U a b := by
  obtain ⟨m, b, hb, -⟩ := tr_apply_allR (hW.runs hW.mem) (hfg O hW.mem).1 (hxy O hW.mem).1 ha
  have key : ∀ W, Ws W → ∀ {f g : Value} {xs ys : List Value} {n m : Int} {a b : Value},
      TR W P (.FunctionType Ts U) f g → TRL W P Ts xs ys → apply O P true n f xs = .Ok a →
        apply O P true m g ys = .Ok b → TR W P U a b := fun W h {f g xs ys n m a b} hfg hxy ha hb => by
    obtain ⟨m', b', hb', hab⟩ := tr_apply_allR (hW.runs h) hfg hxy (hW.up h ha)
    cases (hW.runs h).uniq (hW.up h hb) hb'
    exact hab
  exact ⟨m, b, hb, fun W h => key W h (hf W h) (hx W h) ha ha,
    fun W h => key W h (hg W h) (hy W h) hb hb, .inl fun W h =>
      ⟨key W h (hfg W h).1 (hxy W h).1 ha hb, key W h (hfg W h).2 (hxy W h).2 hb ha⟩⟩

/-- Equivalent function values, applied to equivalent arguments, have equivalent results. -/
theorem results_ev (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) (hg : SelfW Ws P (.FunctionType Ts U) g)
    (hfg : Inox.Equivalent.EV f g) {xs ys : List Value} (hx : SelfsW Ws P Ts xs)
    (hy : SelfsW Ws P Ts ys) (hxy : Inox.Equivalent.EVs xs ys) {n : Int} {a : Value}
    (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ StepW Ws P U a b := by
  obtain ⟨b, hb, hab⟩ := ((hW.runs hW.mem).ev hfg hxy).ok ha
  have key : ∀ W, Ws W → ∀ {f : Value} {xs : List Value} {n : Int} {a : Value},
      TR W P (.FunctionType Ts U) f f → TRL W P Ts xs xs → apply O P true n f xs = .Ok a →
        TR W P U a a := fun W h {f xs n a} hf hx ha => by
    obtain ⟨m', a', ha', haa⟩ := tr_apply_allR (hW.runs h) hf hx (hW.up h ha)
    cases (hW.runs h).uniq (hW.up h ha) ha'
    exact haa
  exact ⟨n, b, hb, fun W h => key W h (hf W h) (hx W h) ha,
    fun W h => key W h (hg W h) (hy W h) hb, .inr hab⟩

/-- Function values of one step, applied to one list of arguments, give results of one step. -/
theorem stepW_fun (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : StepW Ws P (.FunctionType Ts U) f g) {xs : List Value} (hs : SelfsW Ws P Ts xs) {n : Int}
    {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g xs = .Ok b ∧ StepW Ws P U a b :=
  hf.2.2.elim
    (fun h => results_tr hW hf.1 hf.2.1 h hs hs (fun W hW => ⟨hs W hW, hs W hW⟩) ha)
    fun h => results_ev hW hf.1 hf.2.1 h hs hs (Inox.Equivalent.values_refl' xs) ha

/-- One function value, applied to lists of arguments of one step, gives results of one step. -/
theorem stepW_args (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) {xs ys : List Value} (hs : StepLW Ws P Ts xs ys)
    {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m f ys = .Ok b ∧ StepW Ws P U a b :=
  hs.2.2.elim
    (fun h => results_tr hW hf hf (fun W hW => ⟨hf W hW, hf W hW⟩) hs.1 hs.2.1 h ha)
    fun h => results_ev hW hf hf (Inox.Equivalent.eqv_refl f) hs.1 hs.2.1 h ha

/-- Results that the steps of a chain keep, the chain keeps, both ways. -/
theorem gen_results {α : Type} {S : α → α → Prop} (hS : ∀ {a b}, S a b → S b a)
    {R : Value → Value → Prop} {H : α → Value → Prop}
    (h : ∀ {x y}, S x y → ∀ a, H x a → ∃ b, H y b ∧ Gen R a b) {x y : α} (hg : Gen S x y) :
    (∀ a, H x a → ∃ b, H y b ∧ Gen R a b) ∧ (∀ b, H y b → ∃ a, H x a ∧ Gen R a b) := by
  induction hg with
  | step hs =>
    refine ⟨h hs, fun b hb => ?_⟩
    obtain ⟨a, ha, hba⟩ := h (hS hs) b hb
    exact ⟨a, ha, .symm hba⟩
  | symm _ ih =>
    exact ⟨fun b hb => let ⟨a, ha, h⟩ := ih.2 b hb; ⟨a, ha, .symm h⟩,
      fun a ha => let ⟨b, hb, h⟩ := ih.1 a ha; ⟨b, hb, .symm h⟩⟩
  | trans _ _ ih1 ih2 =>
    refine ⟨fun a ha => ?_, fun c hc => ?_⟩
    · obtain ⟨b, hb, hab⟩ := ih1.1 a ha
      obtain ⟨c, hc, hbc⟩ := ih2.1 b hb
      exact ⟨c, hc, .trans hab hbc⟩
    · obtain ⟨b, hb, hbc⟩ := ih2.2 c hc
      obtain ⟨a, ha, hab⟩ := ih1.2 b hb
      exact ⟨a, ha, .trans hab hbc⟩

/-- Along a chain of function values, at fixed arguments related to themselves: results of one
class, both ways. -/
theorem sameW_apply_fun (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {xs : List Value}
    (hxs : SelfsW Ws P Ts xs) {f g : Value} (h : SameW Ws P (.FunctionType Ts U) f g) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m g xs = .Ok b ∧ SameW Ws P U a b) ∧
    (∀ n b, apply O P true n g xs = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ SameW Ws P U a b) := by
  obtain ⟨h1, h2⟩ := gen_results (H := fun f a => ∃ n, apply O P true n f xs = .Ok a) stepW_symm
    (fun hs _ ⟨_, ha⟩ => let ⟨m, b, hb, hab⟩ := stepW_fun hW hs hxs ha
      ⟨b, ⟨m, hb⟩, .step hab⟩) h
  exact ⟨fun n a ha => let ⟨b, ⟨m, hb⟩, h⟩ := h1 a ⟨n, ha⟩; ⟨m, b, hb, h⟩,
    fun n b hb => let ⟨a, ⟨m, ha⟩, h⟩ := h2 b ⟨n, hb⟩; ⟨m, a, ha, h⟩⟩

/-- A function value related to itself, along a chain of lists of arguments: results of one
class, both ways. -/
theorem sameW_apply_args (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f : Value}
    (hf : SelfW Ws P (.FunctionType Ts U) f) {xs ys : List Value} (h : Gen (StepLW Ws P Ts) xs ys) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m f ys = .Ok b ∧ SameW Ws P U a b) ∧
    (∀ n b, apply O P true n f ys = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ SameW Ws P U a b) := by
  obtain ⟨h1, h2⟩ := gen_results (H := fun xs a => ∃ n, apply O P true n f xs = .Ok a) stepLW_symm
    (fun hs _ ⟨_, ha⟩ => let ⟨m, b, hb, hab⟩ := stepW_args hW hf hs ha
      ⟨b, ⟨m, hb⟩, .step hab⟩) h
  exact ⟨fun n a ha => let ⟨b, ⟨m, hb⟩, h⟩ := h1 a ⟨n, ha⟩; ⟨m, b, hb, h⟩,
    fun n b hb => let ⟨a, ⟨m, ha⟩, h⟩ := h2 b ⟨n, hb⟩; ⟨m, a, ha, h⟩⟩

/-- Changing the head of the arguments along a chain. -/
theorem gen_head {T : Ty} {Ts : List Ty} {xs : List Value} (hxs : SelfsW Ws P Ts xs) {a b : Value}
    (h : SameW Ws P T a b) : Gen (StepLW Ws P (T :: Ts)) (a :: xs) (b :: xs) := by
  induction h with
  | step h =>
    exact .step ⟨fun W hW => .cons (h.1 W hW) (hxs W hW), fun W hW => .cons (h.2.1 W hW) (hxs W hW),
      h.2.2.imp (fun h W hW => ⟨.cons (h W hW).1 (hxs W hW), .cons (h W hW).2 (hxs W hW)⟩) fun h => by
        show equiv_values _ _ = true
        unfold equiv_values
        exact Bool.and_eq_true_iff.mpr ⟨h, Inox.Equivalent.values_refl' xs⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Changing the tail of the arguments along a chain. -/
theorem gen_tail {T : Ty} {Ts : List Ty} {a : Value} (ha : SelfW Ws P T a) {xs ys : List Value}
    (h : Gen (StepLW Ws P Ts) xs ys) : Gen (StepLW Ws P (T :: Ts)) (a :: xs) (a :: ys) := by
  induction h with
  | step h =>
    exact .step ⟨fun W hW => .cons (ha W hW) (h.1 W hW), fun W hW => .cons (ha W hW) (h.2.1 W hW),
      h.2.2.imp (fun h W hW => ⟨.cons (ha W hW) (h W hW).1, .cons (ha W hW) (h W hW).2⟩) fun h => by
        show equiv_values _ _ = true
        unfold equiv_values
        exact Bool.and_eq_true_iff.mpr ⟨Inox.Equivalent.eqv_refl a, h⟩⟩
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem genL_self {Ts : List Ty} {xs ys : List Value} (h : Gen (StepLW Ws P Ts) xs ys) :
    SelfsW Ws P Ts xs ∧ SelfsW Ws P Ts ys := by
  induction h with
  | step h => exact ⟨h.1, h.2.1⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩

/-- Arguments of one class position by position are one chain of lists. -/
theorem gen_of_relTs : ∀ {Ts : List Ty} {xs ys : List Value}, RelTs (SameW Ws P) Ts xs ys →
    Gen (StepLW Ws P Ts) xs ys
  | [], [], [], _ => .step ⟨fun _ _ => .nil, fun _ _ => .nil, .inl fun _ _ => ⟨.nil, .nil⟩⟩
  | _ :: _, _ :: _, _ :: _, ⟨h, t⟩ => by
    have ht := gen_of_relTs t
    exact .trans (gen_head (genL_self ht).1 h) (gen_tail (sameW_self h).2 ht)
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => h.elim

/-- Function values of one class, applied to arguments of one class position by position, have
results of one class. -/
theorem sameW_apply (hW : Worlds Ws O P) {Ts : List Ty} {U : Ty} {f g : Value}
    (hf : SameW Ws P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (SameW Ws P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ SameW Ws P U a b := by
  have hg := gen_of_relTs hx
  obtain ⟨m, b, hb, hab⟩ := (sameW_apply_fun hW (genL_self hg).1 hf).1 n a ha
  obtain ⟨m', c, hc, hbc⟩ := (sameW_apply_args hW (sameW_self hf).2 hg).1 m b hb
  exact ⟨m', c, hc, .trans hab hbc⟩

/-! ## The classes of the codes -/

/-- The oracles with which the values of one class are related: the oracle, and, where the program
doesn't compare functions, its evaluation with any answers that agree with determination. A
function value may assume a proposition that isn't determined; its typing speaks of its results
with all such answers. Extensional equality compares the results with the oracle's answers only. -/
def World (O : Oracle) (P : Program) (W : Oracle) : Prop :=
  W = O ∨ ¬Inox.Bridge.IsExt P ∧ ∃ qa, O.ConsistentC qa ∧ W = O.withAnswers qa

theorem world_self : World O P O := .inl rfl

theorem world_ext (hE : Inox.Bridge.IsExt P) {W : Oracle} (h : World O P W) : W = O :=
  h.elim id fun h => (h.1 hE).elim

/-- The value `a` is related to itself at the type `T`, with every oracle of `World`. -/
abbrev SelfT (O : Oracle) (P : Program) : Ty → Value → Prop := SelfW (World O P) P

theorem SelfT.tr {T : Ty} {a : Value} (h : SelfT O P T a) : TR O P T a a := h O world_self

/-- Where the program compares functions, the oracle is the only one of `World`. -/
theorem selfT_ext (hE : Inox.Bridge.IsExt P) {T : Ty} {a : Value} (h : TR O P T a a) :
    SelfT O P T a := fun _ hW => world_ext hE hW ▸ h

/-- The arguments `xs` are related to themselves at the types `Ts`, with every oracle of
`World`. -/
abbrev SelfTs (O : Oracle) (P : Program) : List Ty → List Value → Prop := SelfsW (World O P) P

/-- One step of a class at the type `T`, with the oracles of `World`. -/
abbrev CStep (O : Oracle) (P : Program) : Ty → Value → Value → Prop := StepW (World O P) P

theorem cstep_self {T : Ty} {a : Value} (h : SelfT O P T a) : CStep O P T a a := stepW_self h

theorem cstep_symm {T : Ty} {a b : Value} (h : CStep O P T a b) : CStep O P T b a := stepW_symm h

/-- Values of one class at the type `T`. -/
abbrev CSame (O : Oracle) (P : Program) (T : Ty) : Value → Value → Prop := Gen (CStep O P T)

theorem csame_self {T : Ty} {a b : Value} (h : CSame O P T a b) :
    SelfT O P T a ∧ SelfT O P T b := sameW_self h

theorem runs_world (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {W : Oracle}
    (h : World O P W) : Runs W P := by
  rcases h with rfl | ⟨-, qa, hqa, rfl⟩
  · exact runs_of_sound hO hT
  · exact runs_withAnswers hO hqa

/-- A result with the oracle's answers is one with every oracle of `World`. -/
theorem apply_world {P' : Program} (hT : O.TypingWF P') {W : Oracle}
    (h : World O P W) {n : Int} {f : Value} {vs : List Value} {v : Value}
    (ha : apply O P true n f vs = .Ok v) : apply W P true n f vs = .Ok v := by
  rcases h with rfl | ⟨-, qa, hqa, rfl⟩
  · exact ha
  · classical
    rw [← Inox.QEquiv.apply_with_eq]
    rw [← apply_with_answer_eq] at ha
    let qa1 : Question → Bool := fun q => qa q || O.answer q
    have hag : AgreeGuard qa1 qa := by
      constructor <;> intro Q env p <;> simp only [qa1] <;>
        rw [Bool.or_eq_left_iff_imp] <;> intro hq <;>
        exact hqa.2 _ _ (hT.true_detC _ (by simp [Question.IsExt]) hq)
    rw [← apply_with_congr' (fun _ => hag)]
    exact apply_with_ok_mono (fun q hq => by simp [qa1, hq]) ha

theorem worlds_world (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') :
    Worlds (World O P) O P := ⟨world_self, runs_world hO hT, apply_world hT⟩

/-- `sameW_apply_fun` for the classes of the codes. -/
theorem csame_apply_fun (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {xs : List Value} (hxs : SelfTs O P Ts xs) {f g : Value}
    (h : CSame O P (.FunctionType Ts U) f g) :
    (∀ n a, apply O P true n f xs = .Ok a → ∃ m b, apply O P true m g xs = .Ok b ∧ CSame O P U a b) ∧
    (∀ n b, apply O P true n g xs = .Ok b → ∃ m a, apply O P true m f xs = .Ok a ∧ CSame O P U a b) :=
  sameW_apply_fun (worlds_world hO hT) hxs h

/-- Codes by classes keep the application graph a function: function values of one class,
applied to arguments of one class position by position, have results of one class. -/
theorem csame_apply (hO : O.Sound) {P' : Program} (hT : O.TypingWF P') {Ts : List Ty} {U : Ty}
    {f g : Value}
    (hf : CSame O P (.FunctionType Ts U) f g) {xs ys : List Value}
    (hx : RelTs (CSame O P) Ts xs ys) {n : Int} {a : Value} (ha : apply O P true n f xs = .Ok a) :
    ∃ m b, apply O P true m g ys = .Ok b ∧ CSame O P U a b :=
  sameW_apply (worlds_world hO hT) hf hx ha

/-- Closures of a type-checked lambda in environments related both ways, each related to itself,
with every oracle of `World`, are one step of a class at their type: four instances of
`TR.clo`. -/
theorem cstep_clo {GT : List (Id × List Ty × List Ty × Ty)} (hGT : GTOk P GT) (σ : List (Id × Ty))
    {Γ : List (Id × Ty)} {U : Ty} {ps : List Param} {b : Expr} {tys : List TypeBinding}
    {vs1 vs2 : List Binding}
    (hb : tcE (pCs P) (pSs P) GT σ ((param_ids ps).zip
      (erase_all ((param_types ps).map (esubst fun x => σ.lookup x))) ++ Γ) b = some U)
    (h : ∀ W, World O P W → TEnv W P Γ vs1 vs2 ∧ TEnv W P Γ vs2 vs1 ∧ TEnv W P Γ vs1 vs1 ∧
      TEnv W P Γ vs2 vs2) (hag : TyAgree σ tys) :
    CStep O P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
      (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) :=
  have key : ∀ {W : Oracle} {vs1 vs2 : List Binding}, TEnv W P Γ vs1 vs2 →
      TR W P (.FunctionType (erase_all ((param_types ps).map (esubst fun x => σ.lookup x)))
        (erase U)) (.ClosureV ps b (.Env tys vs1)) (.ClosureV ps b (.Env tys vs2)) :=
    fun h => .clo GT hGT σ Γ hb h.1 h.2.1 h.2.2 hag
  ⟨fun W hW => key (h W hW).2.2.1, fun W hW => key (h W hW).2.2.2,
    .inl fun W hW => ⟨key (h W hW).1, key (h W hW).2.1⟩⟩

/-! ## Codes by classes, at a type -/

/-- A representative of the class of `v` at the type `T`, the same for every value of the
class. -/
noncomputable def crep (O : Oracle) (P : Program) (T : Ty) (v : Value) : Value :=
  @Classical.epsilon Value ⟨v⟩ (CSame O P T v)

theorem crep_same {T : Ty} {v : Value} (hv : SelfT O P T v) : CSame O P T v (crep O P T v) :=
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
  if SelfT O P T v then 2 * Inox.Countable.valueCode (crep O P T v) + 1 else vcode v

/-- Values of one class at `T` have one code at `T`. -/
theorem chainCode_eq {T : Ty} {v w : Value} (h : CSame O P T v w) :
    chainCode O P T v = chainCode O P T w := by
  unfold chainCode
  rw [ite_eq_left (csame_self h).1, ite_eq_left (csame_self h).2, crep_eq h]

/-- Values of one code at `T` are the same value or of one class at `T`. -/
theorem chainCode_inv {T : Ty} {v w : Value} (h : chainCode O P T v = chainCode O P T w) :
    v = w ∨ CSame O P T v w := by
  unfold chainCode at h
  by_cases hv : SelfT O P T v <;> by_cases hw : SelfT O P T w
  · rw [ite_eq_left hv, ite_eq_left hw] at h
    have hr : crep O P T v = crep O P T w := Inox.Countable.valueCode_inj (by omega)
    exact .inr (.trans (crep_same hv) (hr ▸ .symm (crep_same hw)))
  · rw [ite_eq_left hv, ite_eq_right hw] at h; simp only [vcode] at h; omega
  · rw [ite_eq_right hv, ite_eq_left hw] at h; simp only [vcode] at h; omega
  · rw [ite_eq_right hv, ite_eq_right hw] at h; exact .inl (vcode_inj h)

end Inox.Joined
