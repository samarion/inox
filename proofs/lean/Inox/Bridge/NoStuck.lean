/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Bridge.Agreement

/-!
# Expressions of the fragment that don't get stuck

Under `PartialFunctions`, an instance of a quantifier that gets stuck doesn't count against it, as
in the semantics. Inox's solvers then state an instance as holding unless it fails (`body ∨ fails`),
except where the body can't fail (`isPartiallyPure`). The rules of the checker that read an instance
as its body alone are sound only for such bodies: `safeB` is the checker's version of this test,
and an expression of the fragment (`HasTy`) that passes it never gets stuck (`noStuck`), at any
type, wherever its variables have values of their types.
-/

namespace Inox.Bridge
open Inox.Semantics Inox.FMono

/-- Destructure a value of a type of the bridge of numbers, Booleans or bit vectors. -/
macro "vd " h:ident : tactic => `(tactic| first
  | (obtain ⟨_, hv⟩ := hasV_int $h; subst hv)
  | (obtain ⟨_, hv, _, _, _⟩ := hasV_bv $h; subst hv)
  | (obtain ⟨_, hv⟩ := hasV_real $h; subst hv)
  | (obtain ⟨_, hv⟩ := hasV_bool $h; subst hv))

/-- The variables of `Γ` have values in `env`. -/
def EnvBd (Γ : List (Id × Ty)) (env : Env) : Prop :=
  ∀ x T, Γ.lookup x = some T → ∃ v, lookup_var (env_vars env) x = .Ok v

theorem nth_ns : ∀ {vs : List Value} {i : Int}, 1 ≤ i → (i - 1).toNat < vs.length → nth vs i ≠ .Stuck
  | [], _, _, h => by simp at h
  | _ :: vs, i, h1, h2 => by
    rw [nth]
    by_cases hi : i = 1
    · simp [hi]
    · rw [dite_eq_right hi]
      apply nth_ns (by omega)
      simp only [List.length_cons] at h2
      omega

theorem mem_zip_left {α β : Type} :
    ∀ {as : List α} {bs : List β}, as.length = bs.length → ∀ {a}, a ∈ as → ∃ b, (a, b) ∈ as.zip bs
  | [], _, _, _, ha => by cases ha
  | _ :: _, [], h, _, _ => by simp at h
  | x :: xs, y :: ys, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_left (bs := ys) (by simpa using h) ha'
      exact ⟨b, by simp [hb]⟩

/-- As many variables as values are bound. -/
theorem bind_all_ns : ∀ (xs : List Id) (vs : List Value), xs.length = vs.length →
    bind_all xs vs ≠ .Stuck
  | [], [], _, h => by rw [bind_all] at h; cases h
  | x :: xs, v :: vs, hl, h => by
    rw [bind_all] at h
    split at h
    · cases h
    · exact bind_all_ns xs vs (by simpa using hl) ‹_›
    · cases h
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

section
variable {G : Graph} {O : Oracle} {P : Program}

theorem and_ns {n : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval_bool G O P n env e ≠ .Stuck) →
      feval_and G O P n env es ≠ .Stuck
  | [], _, h' => by rw [Semantics.feval_andA] at h'; cases h'
  | e :: es, h, h' => by
    rw [Semantics.feval_andA] at h'
    split at h'
    · split at h'
      · exact and_ns (fun x hx => h x (.tail _ hx)) h'
      · cases h'
    · exact h e (.head _) ‹_›
    · cases h'

theorem or_ns {n : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval_bool G O P n env e ≠ .Stuck) →
      feval_or G O P n env es ≠ .Stuck
  | [], _, h' => by rw [Semantics.feval_orA] at h'; cases h'
  | e :: es, h, h' => by
    rw [Semantics.feval_orA] at h'
    split at h'
    · split at h'
      · cases h'
      · exact or_ns (fun x hx => h x (.tail _ hx)) h'
    · exact h e (.head _) ‹_›
    · cases h'

theorem list_ns {n : Int} {env : Env} :
    ∀ {es : List Expr}, (∀ e ∈ es, feval G O P n env e ≠ .Stuck) →
      feval_list G O P n env es ≠ .Stuck
  | [], _, h' => by rw [Semantics.feval_listA] at h'; cases h'
  | e :: es, h, h' => by
    rw [Semantics.feval_listA] at h'
    split at h'
    · split at h'
      · cases h'
      · exact list_ns (fun x hx => h x (.tail _ hx)) ‹_›
      · cases h'
    · exact h e (.head _) ‹_›
    · cases h'

variable [FunTyping] [FunCodes] {D : List Data}

/-- `e` doesn't get stuck with `n` fuel wherever the variables of `Γ` have values of their types. -/
def NS (G : Graph) (O : Oracle) (P : Program) (D : List Data) (n : Int) (Γ : List (Id × Ty))
    (e : Expr) : Prop :=
  ∀ env, EnvTy D Γ env → EnvBd Γ env → feval G O P n env e ≠ .Stuck

theorem bool_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .BooleanType) :
    feval_bool G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_boolA] at h
  split at h
  · rename_i v hv
    obtain ⟨_, rfl⟩ := hasV_bool (h2 _ hv)
    simp at h
  · exact h1 ‹_›
  · cases h

theorem int_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .IntegerType) :
    feval_int G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_intA] at h
  split at h
  · rename_i v hv
    obtain ⟨_, rfl⟩ := hasV_int (h2 _ hv)
    simp at h
  · exact h1 ‹_›
  · cases h

theorem string_ns {n : Int} {env : Env} {e : Expr} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v .StringType) :
    feval_string G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_stringA] at h
  split at h
  · rename_i v hv
    have := h2 _ hv
    cases v <;> first | no_hasV this | simp at h
  · exact h1 ‹_›
  · cases h

set_option hygiene false in
/-- A binary operation of numbers, bit vectors or comparisons: its operands don't get stuck, and
the operation doesn't on values of their types. -/
macro "ns_bin " ha:ident hb:ident iha:ident ihb:ident : tactic => `(tactic| (
  intro hs env hE hB hst
  simp only [safeB, Bool.and_eq_true] at hs
  rw [fevalA] at hst
  split at hst
  · rename_i x hx
    split at hst
    · rename_i y hy
      have hx' := ((ev hO hty hS hPD hct $ha) env _ hE hx).1
      have hy' := ((ev hO hty hS hPD hct $hb) env _ hE hy).1
      vd hx'
      vd hy'
      simp [arith_plus, arith_minus, arith_times, arith_lt, arith_le, bv_binary, same_bv,
        real] at hst <;> simp_all [Rat.den_nz]
    · exact $ihb hs.2 env hE hB ‹_›
    · cases hst
  · exact $iha hs.1 env hE hB ‹_›
  · cases hst))

/-- The set operation doesn't get stuck on an operand that doesn't, of a type of sets. -/
theorem set_ns {n : Int} {env : Env} {e : Expr} {A : Ty} (h1 : feval G O P n env e ≠ .Stuck)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v (.SetType A)) :
    feval_set G O P n env e ≠ .Stuck := by
  intro h
  rw [Semantics.feval_setA] at h
  split at h
  · rename_i v hv
    obtain ⟨_, _, rfl, -⟩ := hasV_set (h2 _ hv)
    simp at h
  · exact h1 ‹_›
  · cases h

/-- The elements of the value of a set are of the type of its elements. -/
theorem set_elems_hasV {n : Int} {env : Env} {e : Expr} {A : Ty} {v : Value}
    (h : feval_set G O P n env e = .Ok v)
    (h2 : ∀ v, feval G O P n env e = .Ok v → HasV D v (.SetType A)) :
    ∀ x ∈ set_elems v, HasV D x A := by
  obtain ⟨B, xs, rfl, -, -, hxs⟩ := hasV_set (h2 _ (eval_set_ok h))
  exact hxs

/-- The comparisons of the values of the type `A` give results. -/
def CmpOk (O : Oracle) (P : Program) (D : List Data) (A : Ty) : Prop :=
  ∀ n x y, HasV D x A → HasV D y A → ∃ c, O.value_eq P n x y = .Ok c

section Collections
variable {A : Ty} {n : Int}

omit [FunCodes] in
theorem contains_ok (hO : O.Sound) (hC : CmpOk O P D A) : ∀ {xs : List Value} {v : Value},
    (∀ x ∈ xs, HasV D x A) → HasV D v A →
    ∃ b, O.set_contains P n xs v = .Ok b
  | [], _, _, _ => ⟨_, by rw [hO.set_contains]⟩
  | x :: xs, v, hxs, hv => by
    obtain ⟨c, hc⟩ := hC n x v (hxs x (.head _)) hv
    obtain ⟨b, hb⟩ := contains_ok hO hC (fun a ha => hxs a (.tail _ ha)) hv
    rw [hO.set_contains]
    simp only [hc, hb]
    cases c <;> simp

omit [FunCodes] in
theorem subset_total (hO : O.Sound) (hC : CmpOk O P D A) : ∀ {xs ys : List Value},
    (∀ x ∈ xs, HasV D x A) → (∀ y ∈ ys, HasV D y A) →
    ∃ b, O.subset P n xs ys = .Ok b
  | [], _, _, _ => ⟨_, by rw [hO.subset]⟩
  | x :: xs, ys, hxs, hys => by
    obtain ⟨c, hc⟩ := contains_ok hO hC (n := n) hys (hxs x (.head _))
    obtain ⟨b, hb⟩ := subset_total hO hC (fun a ha => hxs a (.tail _ ha)) hys
    rw [hO.subset]
    simp only [hc, hb]
    cases c <;> simp

omit [FunCodes] in
theorem insert_total (hO : O.Sound) (hC : CmpOk O P D A) {xs : List Value} {v : Value}
    (hxs : ∀ x ∈ xs, HasV D x A) (hv : HasV D v A) :
    ∃ ys, set_insert O P n xs v = .Ok ys ∧ ∀ y ∈ ys, HasV D y A := by
  have hcons : ∀ y ∈ v :: xs, HasV D y A := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact hxs y hy
  obtain ⟨c, hc⟩ := contains_ok hO hC (n := n) hxs hv
  rw [set_insert]
  split
  · exact ⟨_, rfl, hcons⟩
  · rw [hc]
    cases c
    · exact ⟨_, by simp, hcons⟩
    · exact ⟨_, by simp, hxs⟩

omit [FunCodes] in
theorem insert_all_total (hO : O.Sound) (hC : CmpOk O P D A) : ∀ {vs xs : List Value},
    (∀ x ∈ xs, HasV D x A) → (∀ v ∈ vs, HasV D v A) →
    ∃ ys, set_insert_all O P n xs vs = .Ok ys
  | [], _, _, _ => ⟨_, by rw [set_insert_all]⟩
  | v :: vs, xs, hxs, hvs => by
    obtain ⟨ys, hys, hy⟩ := insert_total hO hC (n := n) hxs (hvs v (.head _))
    obtain ⟨zs, hzs⟩ := insert_all_total hO hC hy (fun a ha => hvs a (.tail _ ha))
    exact ⟨zs, by rw [set_insert_all]; simp only [hys, hzs]⟩

omit [FunCodes] in
theorem filter_total (hO : O.Sound) (hC : CmpOk O P D A) {ys : List Value} {keep : Bool}
    (hys : ∀ y ∈ ys, HasV D y A) :
    ∀ {xs : List Value}, (∀ x ∈ xs, HasV D x A) → ∃ zs, set_filter O P n xs ys keep = .Ok zs
  | [], _ => ⟨_, by rw [set_filter]⟩
  | x :: xs, hxs => by
    obtain ⟨c, hc⟩ := contains_ok hO hC (n := n) hys (hxs x (.head _))
    obtain ⟨zs, hzs⟩ := filter_total hO hC (keep := keep) hys (fun a ha => hxs a (.tail _ ha))
    rw [set_filter]
    simp only [hc, hzs]
    split <;> exact ⟨_, rfl⟩

omit [FunCodes] in
theorem remove_total (hC : CmpOk O P D A) {B : Ty} {k : Value} (hk : HasV D k A) :
    ∀ {xs : List MapEntry}, (∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) → ∃ ys, map_remove O P n xs k = .Ok ys
  | [], _ => ⟨_, by rw [map_remove]⟩
  | .MapEntry a b :: xs, hxs => by
    obtain ⟨c, hc⟩ := hC n a k (hxs (.MapEntry a b) (.head _)).1 hk
    obtain ⟨zs, hzs⟩ := remove_total hC hk (fun e he => hxs e (.tail _ he))
    rw [map_remove]
    simp only [hc, hzs]
    cases c <;> simp

omit [FunCodes] in
theorem put_total (hC : CmpOk O P D A) {B : Ty} {k v : Value} (hk : HasV D k A)
    {xs : List MapEntry} (hxs : ∀ e ∈ xs, HasV D (entKey e) A ∧ HasV D (entVal e) B) :
    ∃ ys, map_put O P n xs k v = .Ok ys := by
  obtain ⟨zs, hzs⟩ := remove_total hC (n := n) hk hxs
  exact ⟨_, by rw [map_put, hzs]⟩

end Collections

theorem cmpOk_of_eqTy (hD : DataOk D) (hO : O.Sound) (hPD : ProgData D P) {A : Ty}
    (hE : EqTy D A) : CmpOk O P D A :=
  fun _ _ _ hx hy => ⟨_, value_eq_hasV hD hO P hPD hE hx hy⟩

theorem envBd_bind {Γ : List (Id × Ty)} {env : Env} {x : Id} {T : Ty} {w : Value}
    (hB : EnvBd Γ env) : EnvBd ((x, T) :: Γ) (env_bind env x w) := by
  intro y Y hy
  rw [lookup_env_bind]
  by_cases h : y = x
  · exact ⟨w, by simp [h]⟩
  · obtain ⟨v, hv⟩ := hB y Y (by simpa [List.lookup, beq_false_of_ne h] using hy)
    exact ⟨v, by simp [h, hv]⟩

set_option hygiene false in
/-- An operation on two sets doesn't get stuck, by the total operation `t` on their elements. -/
macro "ns_sets " hs0:ident hu:ident ihs:ident ihu:ident t:term : tactic => `(tactic| (
  intro hs env hE hB hst
  simp only [safeB, Bool.and_eq_true, tyE_eq $hs0] at hs
  have hC := cmpOk_of_eqTy hS.data hO hPD (eqTy_of_check hS.data hs.2)
  have hv1 := fun v h => ((ev hO hty hS hPD hct $hs0) env v hE h).1
  have hv2 := fun v h => ((ev hO hty hS hPD hct $hu) env v hE h).1
  rw [fevalA] at hst
  split at hst
  · rename_i x hx
    split at hst
    · rename_i y hy
      obtain ⟨_, hr⟩ := $t (set_elems_hasV hx hv1) (set_elems_hasV hy hv2)
      rw [hr] at hst
      cases hst
    · exact set_ns ($ihu hs.1.2 env hE hB) hv2 ‹_›
    · cases hst
  · exact set_ns ($ihs hs.1.1 env hE hB) hv1 ‹_›
  · cases hst))

theorem noStuck {S : List Sig} (hO : O.Sound) (hty : Inox.Extend.LogosTyping) (hS : SigOk D S)
    (hPD : ProgData D P) {n : Int} (hct : CallTy G O P D S n)
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : HasTy D S Γ e T) : safeB D S Γ e = true → NS G O P D n Γ e := by
  induction h with
  | var hx _ =>
    intro _ env _ hB hst
    rw [fevalA] at hst
    obtain ⟨v, hv⟩ := hB _ _ hx
    rw [hv] at hst; cases hst
  | int _ => intro _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | bool _ => intro _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | plus ha hb iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      split at hst
      · rename_i y hy
        obtain ⟨_, rfl⟩ := hasV_int ((ev hO hty hS hPD hct ha) env _ hE hx).1
        obtain ⟨_, rfl⟩ := hasV_int ((ev hO hty hS hPD hct hb) env _ hE hy).1
        simp [arith_plus] at hst
      · exact ihb hs.2 env hE hB ‹_›
      · cases hst
    · exact iha hs.1 env hE hB ‹_›
    · cases hst

  | minus ha hb iha ihb => ns_bin ha hb iha ihb
  | times ha hb iha ihb => ns_bin ha hb iha ihb
  | bvPlus ha hb iha ihb => ns_bin ha hb iha ihb
  | bvMinus ha hb iha ihb => ns_bin ha hb iha ihb
  | bvTimes ha hb iha ihb => ns_bin ha hb iha ihb
  | rPlus ha hb iha ihb => ns_bin ha hb iha ihb
  | rMinus ha hb iha ihb => ns_bin ha hb iha ihb
  | rTimes ha hb iha ihb => ns_bin ha hb iha ihb
  | lt ha hb iha ihb => ns_bin ha hb iha ihb
  | gt ha hb iha ihb => ns_bin ha hb iha ihb
  | le ha hb iha ihb => ns_bin ha hb iha ihb
  | ge ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLt ha hb iha ihb => ns_bin ha hb iha ihb
  | bvGt ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLe ha hb iha ihb => ns_bin ha hb iha ihb
  | bvGe ha hb iha ihb => ns_bin ha hb iha ihb
  | sLt ha hb iha ihb => ns_bin ha hb iha ihb
  | sGt ha hb iha ihb => ns_bin ha hb iha ihb
  | sLe ha hb iha ihb => ns_bin ha hb iha ihb
  | sGe ha hb iha ihb => ns_bin ha hb iha ihb
  | rLt ha hb iha ihb => ns_bin ha hb iha ihb
  | rGt ha hb iha ihb => ns_bin ha hb iha ihb
  | rLe ha hb iha ihb => ns_bin ha hb iha ihb
  | rGe ha hb iha ihb => ns_bin ha hb iha ihb
  | bvAnd ha hb iha ihb => ns_bin ha hb iha ihb
  | bvOr ha hb iha ihb => ns_bin ha hb iha ihb
  | bvXor ha hb iha ihb => ns_bin ha hb iha ihb
  | bvShl ha hb iha ihb => ns_bin ha hb iha ihb
  | bvAShr ha hb iha ihb => ns_bin ha hb iha ihb
  | bvLShr ha hb iha ihb => ns_bin ha hb iha ihb
  | ite hc _ _ ihc iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · exact iha hs.1.2 env hE hB hst
      · exact ihb hs.2 env hE hB hst
    · exact bool_ns (ihc hs.1.1 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hc) env _ hE h).1) ‹_›
    · cases hst
  | and hes ih =>
    intro hs env hE hB hst
    simp only [safeB, List.all_eq_true] at hs
    rw [fevalA] at hst
    exact and_ns (fun e he => bool_ns (ih e he (hs e he) env hE hB)
      (fun _ h => ((ev hO hty hS hPD hct (hes e he)) env _ hE h).1)) hst
  | or hes ih =>
    intro hs env hE hB hst
    simp only [safeB, List.all_eq_true] at hs
    rw [fevalA] at hst
    exact or_ns (fun e he => bool_ns (ih e he (hs e he) env hE hB)
      (fun _ h => ((ev hO hty hS hPD hct (hes e he)) env _ hE h).1)) hst
  | not ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact bool_ns (iha hs env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | implies ha hb iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · split at hst
        · cases hst
        · exact bool_ns (ihb hs.2 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
        · cases hst
      · cases hst
    · exact bool_ns (iha hs.1 env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | @equals _ _ _ T ha hb _ iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    have hT : EqTy D T := eqTy_of_check hS.data (by rw [← tyE_eq ha]; exact hs.2)
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      split at hst
      · rename_i y hy
        rw [value_eq_hasV hS.data hO P hPD hT ((ev hO hty hS hPD hct ha) env _ hE hx).1
          ((ev hO hty hS hPD hct hb) env _ hE hy).1] at hst
        simp at hst
      · exact ihb hs.1.2 env hE hB ‹_›
      · cases hst
    · exact iha hs.1.1 env hE hB ‹_›
    · cases hst
  | uminus ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | bvNeg ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | rNeg ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [arith_neg] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | bvNot ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | u2s ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | s2u ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | narrow ha _ _ iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | widen ha _ iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp [bv_cast] at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | bv2int ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      have hx' := ((ev hO hty hS hPD hct ha) env _ hE hx).1
      vd hx'
      simp at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | int2bv ha _ iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact int_ns (iha hs env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | bvLit _ _ _ => intro _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | strLit _ => intro _ _ _ _ hst; rw [fevalA] at hst; cases hst
  | frac hd => intro _ _ _ _ hst; rw [fevalA] at hst; simp [real, hd] at hst
  | strConcat ha hb iha ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · cases hst
      · exact string_ns (ihb hs.2 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
      · cases hst
    · exact string_ns (iha hs.1 env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | strLen ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · exact string_ns (iha hs env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | substr ha hb hc iha ihb ihc =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · split at hst
      · split at hst
        · split at hst <;> cases hst
        · exact int_ns (ihc hs.2 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hc) env _ hE h).1) ‹_›
        · cases hst
      · exact int_ns (ihb hs.1.2 env hE hB) (fun _ h => ((ev hO hty hS hPD hct hb) env _ hE h).1) ‹_›
      · cases hst
    · exact string_ns (iha hs.1.1 env hE hB) (fun _ h => ((ev hO hty hS hPD hct ha) env _ hE h).1) ‹_›
    · cases hst
  | @adt _ c d i fs _ hc hl _ ih =>
    intro hs env hE hB hst
    simp only [safeB, List.all_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · cases P with
      | Program _ _ _ _ _ _ =>
      obtain ⟨⟨_, hlc, _⟩, hls⟩ := hPD.1 c d i fs hc
      rw [fconstructA] at hst
      simp only [hlc, hls] at hst
      cases hst
    · refine list_ns (fun e he => ?_) ‹_›
      obtain ⟨T', hT'⟩ := mem_zip_left (bs := fs.map Prod.snd) (by simpa using hl) he
      exact ih (e, T') hT' (hs e he) env hE hB
    · cases hst
  | isCons _ ha iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      obtain ⟨_, _, _, _, _, rfl, -⟩ := hasV_data ((ev hO hty hS hPD hct ha) env _ hE hx).1
      simp at hst
    · exact iha hs env hE hB ‹_›
    · cases hst
  | @tuple _ _ _ _ hl _ ih =>
    intro hs env hE hB hst
    simp only [safeB, List.all_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · cases hst
    · refine list_ns (fun e he => ?_) ‹_›
      obtain ⟨T', hT'⟩ := mem_zip_left hl he
      exact ih (e, T') hT' (hs e he) env hE hB
    · cases hst
  | tupSel ha h1 hT iha =>
    intro hs env hE hB hst
    simp only [safeB] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      obtain ⟨_, rfl, hvs⟩ := hasV_tuple ((ev hO hty hS hPD hct ha) env _ hE hx).1
      simp only at hst
      refine nth_ns h1 ?_ hst
      rw [hvs.length_eq]
      exact (List.getElem?_eq_some_iff.mp hT).1
    · exact iha hs env hE hB ‹_›
    · cases hst
  | @invoke _ s args hf hl hargs _ ih =>
    intro hs env hE hB hst
    simp only [safeB, hf, Bool.and_eq_true, List.all_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i vs hvs
      refine hct.2.2.2 s ((findSig_spec hf).1) hs.2 _ vs ?_ hst
      exact (ev_list hE args _ vs (by simpa using hl)
        (fun p hp => ev hO hty hS hPD hct (hargs p hp)) hvs).1
    · refine list_ns (fun e he => ?_) ‹_›
      obtain ⟨T', hT'⟩ := mem_zip_left (bs := s.params.map Prod.snd) (by simpa using hl) he
      exact ih (e, T') hT' (hs.1 e he) env hE hB
    · cases hst
  | letIn _ _ hv _ ihv ihb =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true, tyE_eq hv] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i w hw
      exact ihb hs.2 _ (envTy_bind hE ((ev hO hty hS hPD hct hv) env _ hE hw).1) (envBd_bind hB) hst
    · exact ihv hs.1 env hE hB ‹_›
    · cases hst
  | setEmpty _ =>
    intro _ env _ _ hst
    rw [fevalA, Semantics.feval_listA] at hst
    simp only [set_insert_all] at hst
    cases hst
  | setOne ha _ iha =>
    intro hs env hE hB hst
    simp only [safeB, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i vs hvs
      rw [Semantics.feval_listA] at hvs
      split at hvs
      · rw [Semantics.feval_listA] at hvs
        cases hvs
        rw [set_insert_all_one hO] at hst
        cases hst
      · cases hvs
      · cases hvs
    · exact list_ns (fun e he => by rw [List.mem_singleton.mp he]; exact iha hs.1 env hE hB) ‹_›
    · cases hst
  | setAdd hs0 ha _ ihs iha =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true, tyE_eq ha] at hs
    have hC := cmpOk_of_eqTy hS.data hO hPD (eqTy_of_check hS.data hs.2)
    have hv1 := fun v h => ((ev hO hty hS hPD hct hs0) env v hE h).1
    rw [fevalA] at hst
    split at hst
    · rename_i x hx
      split at hst
      · rename_i y hy
        obtain ⟨_, hr, -⟩ := insert_total hO hC (n := n) (set_elems_hasV hx hv1)
          ((ev hO hty hS hPD hct ha) env _ hE hy).1
        rw [hr] at hst
        cases hst
      · exact iha hs.1.2 env hE hB ‹_›
      · cases hst
    · exact set_ns (ihs hs.1.1 env hE hB) hv1 ‹_›
    · cases hst
  | elementOf ha hs0 _ iha ihs =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true, tyE_eq ha] at hs
    have hC := cmpOk_of_eqTy hS.data hO hPD (eqTy_of_check hS.data hs.2)
    have hv1 := fun v h => ((ev hO hty hS hPD hct hs0) env v hE h).1
    rw [fevalA] at hst
    split at hst
    · rename_i y hy
      split at hst
      · rename_i x hx
        obtain ⟨_, hr⟩ := contains_ok hO hC (n := n) (set_elems_hasV hx hv1)
          ((ev hO hty hS hPD hct ha) env _ hE hy).1
        rw [hr] at hst
        cases hst
      · exact set_ns (ihs hs.1.2 env hE hB) hv1 ‹_›
      · cases hst
    · exact iha hs.1.1 env hE hB ‹_›
    · cases hst
  | subsetOf hs0 hu _ ihs ihu => ns_sets hs0 hu ihs ihu (subset_total hO hC (n := n))
  | setUnion hs0 hu _ ihs ihu => ns_sets hs0 hu ihs ihu (insert_all_total hO hC (n := n))
  | setInter hs0 hu _ ihs ihu =>
    ns_sets hs0 hu ihs ihu (fun h1 h2 => filter_total hO hC (n := n) (keep := true) h2 h1)
  | setDiff hs0 hu _ ihs ihu =>
    ns_sets hs0 hu ihs ihu (fun h1 h2 => filter_total hO hC (n := n) (keep := false) h2 h1)
  | mapApply hm hk ihm ihk =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i mv hmv
      split at hst
      · rename_i x hx
        have hmT := ((ev hO hty hS hPD hct hm) env _ hE hmv).1
        have hEM := (hasV_fragTy hmT).2.2.2
        obtain ⟨_, _, xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map hmT
        dsimp only at hst
        rw [(map_get_hasV hS.data hO P hPD hEM.1 hxs hd ((ev hO hty hS hPD hct hk) env _ hE hx).1).1]
          at hst
        cases hst
      · exact ihk hs.2 env hE hB ‹_›
      · cases hst
    · exact ihm hs.1 env hE hB ‹_›
    · cases hst
  | mapUpdated hm hk hw ihm ihk ihw =>
    intro hs env hE hB hst
    simp only [safeB, Bool.and_eq_true] at hs
    rw [fevalA] at hst
    split at hst
    · rename_i mv hmv
      split at hst
      · rename_i x hx
        split at hst
        · rename_i y hy
          have hmT := ((ev hO hty hS hPD hct hm) env _ hE hmv).1
          have hEM := (hasV_fragTy hmT).2.2.2
          obtain ⟨_, _, xs, d, rfl, -, -, -, -, -, hd, hxs⟩ := hasV_map hmT
          dsimp only at hst
          obtain ⟨_, hr⟩ := put_total (cmpOk_of_eqTy hS.data hO hPD hEM.1) (n := n) (v := y)
            ((ev hO hty hS hPD hct hk) env _ hE hx).1 hxs
          rw [hr] at hst
          cases hst
        · exact ihw hs.2 env hE hB ‹_›
        · cases hst
      · exact ihk hs.1.2 env hE hB ‹_›
      · cases hst
    · exact ihm hs.1.1 env hE hB ‹_›
    · cases hst
  | _ => intro hs; simp [safeB] at hs

end

end Inox.Bridge
