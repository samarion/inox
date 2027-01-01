/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.Coverage.GeneratorReach

@[expose] public section

/-!
# Paths through the replaced values of let variables

`recLets` walks the body of a let with the marked values of its variables (`letVarOf`) replaced by what it binds
the variables to (`replaceT m bd j t`), so that the paths it follows are paths in the replaced term. `withinA_replaceT`
takes such a path back to the source: a path `WithinA L' k top (replaceT m bd j t) s'` to a call `s'` is the
replacement of a path `WithinA L k top t s` to a call `s`, with `s' = replaceT m bd j' s` (`j' ≤ j`) and the
literals `L` those of `L'` before the replacement (`ReplL`).

It needs `bd` to be a symbol (`UConst`) that heads no call (`Headless`), and that no let of `t` marks a value
of a variable of the name of `m` (`NoShadow`): a let body whose marks include `m` is no longer one once `m` is
replaced, so that the path could enter it as an `ite` where the source has a mark.

The replacement keeps the shape of every node other than `m` (`rep_view`, and the inversions `inv_ite` and its
kin), and the readers of the marks follow: `markOf_rep`, `assumeOf_rep`, `letOf_rep` and `letVarOf_rep` take a
shape on the replacement back to the source, `markOf_rep_none` a missing mark.
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge Sites

namespace LetsPaths

/-! ## Lists related elementwise -/

section
variable {α β : Type} {R S : α → β → Prop}

theorem f2_imp (h : ∀ a b, R a b → S a b) : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ S l l'
  | _, _, .nil => .nil
  | _, _, .cons hab hl => .cons (h _ _ hab) (f2_imp h hl)

theorem f2_nil_iff : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → (l = [] ↔ l' = [])
  | _, _, .nil => by simp
  | _, _, .cons _ _ => by simp

theorem f2_mem_left : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {a}, a ∈ l → ∃ b ∈ l', R a b
  | _, _, .nil, _, ha => by cases ha
  | _, _, .cons hab hl, _, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, h⟩ := f2_mem_left hl ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem f2_mem_right : ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → ∀ {b}, b ∈ l' → ∃ a ∈ l, R a b
  | _, _, .nil, _, hb => by cases hb
  | _, _, .cons hab hl, _, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := f2_mem_right hl hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem f2_filterMap {γ δ : Type} {S : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ}
    (h : ∀ a b, R a b → (f a = none ∧ g b = none) ∨ ∃ c d, f a = some c ∧ g b = some d ∧ S c d) :
    ∀ {l : List α} {l' : List β}, List.Forall₂ R l l' → List.Forall₂ S (l.filterMap f) (l'.filterMap g)
  | _, _, .nil => .nil
  | _, _, .cons hab hl => by
    simp only [List.filterMap_cons]
    rcases h _ _ hab with ⟨h1, h2⟩ | ⟨c, d, h1, h2, hcd⟩
    · rw [h1, h2]; exact f2_filterMap h hl
    · rw [h1, h2]; exact .cons hcd (f2_filterMap h hl)

end

/-! ## Subterms -/

theorem subIn_trans {t u w : SmtTerm} (h : SubIn t u) (h' : SubIn u w) : SubIn t w := by
  induction h with
  | refl => exact h'
  | arg ha _ ih => exact .arg ha (ih h')

theorem ns_sub {x : native_String} {t u : SmtTerm} (h : NoShadow x t) (hs : SubIn t u) : NoShadow x u :=
  fun w hw => h w (subIn_trans hs hw)

theorem ns_arg {x : native_String} {t a : SmtTerm} (h : NoShadow x t) (ha : a ∈ argsOf t) : NoShadow x a :=
  ns_sub h (.arg ha .refl)

/-! ## The readers of the marks -/

/-- The left operand of an equality. -/
def eqLhs : SmtTerm → Option SmtTerm
  | .eq m _ => some m
  | _ => none

theorem eqLhs_none {t : SmtTerm} (h : ∀ a b, t ≠ .eq a b) : eqLhs t = none := by
  unfold eqLhs; split
  · exact absurd rfl (h _ _)
  · rfl

theorem letMarks_of_not_eq {c : SmtTerm} (h : ∀ a b, c ≠ .eq a b) : letMarks c = (andParts c).filterMap eqLhs := by
  unfold letMarks; split
  · exact absurd rfl (h _ _)
  · congr 1

theorem andParts_single {c : SmtTerm} (h1 : ∀ x y, c ≠ .and x y) (h2 : c ≠ .Boolean true) : andParts c = [c] := by
  unfold andParts; split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl h2
  · rfl

theorem andParts_sub {c p : SmtTerm} (h : p ∈ andParts c) : SubIn c p := by
  by_cases hand : ∃ x y, c = .and x y
  · obtain ⟨x, y, rfl⟩ := hand
    simp only [andParts, List.mem_cons] at h
    rcases h with rfl | h
    · exact .arg (by simp [argsOf]) .refl
    · exact .arg (by simp [argsOf]) (andParts_sub h)
  · by_cases htr : c = .Boolean true
    · subst htr; rw [show andParts (.Boolean true) = [] from rfl] at h; cases h
    · rw [andParts_single (fun x y e => hand ⟨x, y, e⟩) htr] at h
      rw [List.mem_singleton.mp h]; exact .refl
termination_by sizeOf c

theorem letMarks_sub {c m : SmtTerm} (h : m ∈ letMarks c) : SubIn c m := by
  by_cases he : ∃ a b, c = .eq a b
  · obtain ⟨a, b, rfl⟩ := he
    simp only [letMarks, List.mem_singleton] at h
    subst h; exact .arg (by simp [argsOf]) .refl
  · rw [letMarks_of_not_eq (fun a b e => he ⟨a, b, e⟩)] at h
    obtain ⟨p, hp, hpm⟩ := List.mem_filterMap.mp h
    refine subIn_trans (andParts_sub hp) ?_
    unfold eqLhs at hpm; split at hpm
    · cases hpm; exact .arg (by simp [argsOf]) .refl
    · cases hpm

theorem letVarOf_shape {t v : SmtTerm} {x : native_String} (h : letVarOf t = some (x, v)) :
    ∃ y e, t = .ite (.xor (.eq (.String x) (.String y)) (.Boolean true)) v e := by
  unfold letVarOf at h; split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem letOf_shape {t b : SmtTerm} {ms : List SmtTerm} (h : letOf t = some (ms, b)) :
    ∃ c e, t = .ite (.xor c (.Boolean true)) b e ∧ letVarOf c = none ∧ ms = letMarks c ∧ ms ≠ [] ∧
      ∀ m ∈ ms, (letVarOf m).isSome = true := by
  unfold letOf at h; split at h
  · rename_i c b' e
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        cases h
        simp only [Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at h1
        simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.not_eq_true', not_or, Bool.not_eq_false,
          List.all_eq_true] at h2
        exact ⟨c, e, rfl, h1, rfl, h2.1, h2.2⟩
  · cases h

theorem letOf_mk {c b e : SmtTerm} (h1 : letVarOf c = none) (h2 : letMarks c ≠ [])
    (h3 : ∀ m ∈ letMarks c, (letVarOf m).isSome = true) :
    letOf (.ite (.xor c (.Boolean true)) b e) = some (letMarks c, b) := by
  have h4 : (letMarks c).all (fun m => (letVarOf m).isSome) = true := List.all_eq_true.mpr h3
  have h5 : (letMarks c).isEmpty = false := by
    cases hl : letMarks c with
    | nil => exact absurd hl h2
    | cons _ _ => rfl
  simp [letOf, h1, h4, h5]

theorem letOf_of_letVarOf {t : SmtTerm} {p : native_String × SmtTerm} (h : letVarOf t = some p) : letOf t = none := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, e, rfl⟩ := letVarOf_shape h
  simp [letOf, letVarOf, letMarks]

theorem letOf_sub {t b m : SmtTerm} {ms : List SmtTerm} (h : letOf t = some (ms, b)) (hm : m ∈ ms) : SubIn t m := by
  obtain ⟨c, e, rfl, -, rfl, -, -⟩ := letOf_shape h
  exact .arg (a := .xor c (.Boolean true)) (by simp [argsOf]) (.arg (a := c) (by simp [argsOf]) (letMarks_sub hm))

theorem markOf_arg {t b : SmtTerm} (h : markOf t = some b) : b ∈ argsOf t := by
  unfold markOf at h; split at h
  · cases h; simp [argsOf]
  · split at h
    · cases h; simp [argsOf]
    · cases h
  · cases h

theorem assumeOf_sub {t c b : SmtTerm} (h : assumeOf t = some (c, b)) : SubIn t c := by
  unfold assumeOf at h; split at h
  · cases h
    refine .arg (a := .xor c (.Boolean false)) ?_ (.arg (a := c) ?_ .refl) <;> simp [argsOf]
  · cases h

theorem markOf_false (c b e : SmtTerm) : markOf (.ite (.xor c (.Boolean false)) b e) = some b := rfl

theorem markOf_true (c b e : SmtTerm) : markOf (.ite (.xor c (.Boolean true)) b e) =
    if (letVarOf (.ite (.xor c (.Boolean true)) b e)).isSome || (letOf (.ite (.xor c (.Boolean true)) b e)).isSome
    then some b else none := rfl

/-! ## The shape of a replacement -/

theorem withArgsOf_argsOf_self (t : SmtTerm) : withArgsOf t (argsOf t) = t := by
  cases t <;> rfl

theorem wa_apply {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .Apply x y) :
    ∃ a b, t = .Apply a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_ite {t x y z : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .ite x y z) :
    ∃ a b c, t = .ite a b c ∧ x = g a ∧ y = g b ∧ z = g c := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

theorem wa_and {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .and x y) :
    ∃ a b, t = .and a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_or {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .or x y) :
    ∃ a b, t = .or a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_imp {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .imp x y) :
    ∃ a b, t = .imp a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_xor {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .xor x y) :
    ∃ a b, t = .xor a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_eq {t x y : SmtTerm} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .eq x y) :
    ∃ a b, t = .eq a b ∧ x = g a ∧ y = g b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact ⟨h.1.symm, h.2.symm⟩

theorem wa_bool {t : SmtTerm} {b : Bool} {g : SmtTerm → SmtTerm} (h : withArgsOf t ((argsOf t).map g) = .Boolean b) :
    t = .Boolean b := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact h

theorem wa_string {t : SmtTerm} {s : native_String} {g : SmtTerm → SmtTerm}
    (h : withArgsOf t ((argsOf t).map g) = .String s) : t = .String s := by
  cases t <;> simp [withArgsOf, argsOf] at h ⊢
  exact h


section
variable {m bd : SmtTerm}

theorem rep_succ (n : Nat) (t : SmtTerm) :
    replaceT m bd (n + 1) t = if t = m then bd else withArgsOf t ((argsOf t).map (replaceT m bd n)) := by
  simp only [replaceT, run_mapArgsM_pure]

theorem map_rep_zero (l : List SmtTerm) : l.map (replaceT m bd 0) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih]; rfl

/-- Away from `m`, or at the depth `0`, the replacement is in the arguments, one level down. -/
theorem rep_node {d : Nat} {t : SmtTerm} (h : t = m → d = 0) :
    replaceT m bd d t = withArgsOf t ((argsOf t).map (replaceT m bd (d - 1))) := by
  cases d with
  | zero => rw [Nat.zero_sub, map_rep_zero, withArgsOf_argsOf_self]; rfl
  | succ n =>
    rw [rep_succ, ite_eq_right (fun e => by cases h e)]
    rfl

/-- **The two views of a replacement**: `m` itself replaced by `bd`, or a node whose arguments are replaced. -/
theorem rep_view (d : Nat) (t : SmtTerm) :
    (t = m ∧ d ≠ 0 ∧ replaceT m bd d t = bd) ∨
      ((t = m → d = 0) ∧ replaceT m bd d t = withArgsOf t ((argsOf t).map (replaceT m bd (d - 1)))) := by
  by_cases h : t = m ∧ d ≠ 0
  · obtain ⟨rfl, hd⟩ := h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    exact .inl ⟨rfl, hd, by rw [rep_succ, ite_eq_left rfl]⟩
  · have h' : t = m → d = 0 := fun e => Decidable.byContradiction fun hd => h ⟨e, hd⟩
    exact .inr ⟨h', rep_node h'⟩

theorem rep_inv {d : Nat} {t u : SmtTerm} (hbd : ∃ s T, bd = .UConst s T) (hu : ∀ s T, u ≠ .UConst s T)
    (h : replaceT m bd d t = u) :
    (t = m → d = 0) ∧ u = withArgsOf t ((argsOf t).map (replaceT m bd (d - 1))) := by
  rcases rep_view (m := m) (bd := bd) d t with ⟨_, _, e⟩ | ⟨h1, e⟩
  · obtain ⟨s, T, rfl⟩ := hbd
    exact absurd (h.symm.trans e) (hu s T)
  · exact ⟨h1, h ▸ e⟩

section
variable {d : Nat} {t : SmtTerm} (hbd : ∃ s T, bd = .UConst s T)
include hbd

theorem inv_apply {x y : SmtTerm} (h : replaceT m bd d t = .Apply x y) :
    ∃ a b, t = .Apply a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_apply (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_ite {x y z : SmtTerm} (h : replaceT m bd d t = .ite x y z) :
    ∃ a b c, t = .ite a b c ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b ∧
      z = replaceT m bd (d - 1) c :=
  wa_ite (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_and {x y : SmtTerm} (h : replaceT m bd d t = .and x y) :
    ∃ a b, t = .and a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_and (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_or {x y : SmtTerm} (h : replaceT m bd d t = .or x y) :
    ∃ a b, t = .or a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_or (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_imp {x y : SmtTerm} (h : replaceT m bd d t = .imp x y) :
    ∃ a b, t = .imp a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_imp (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_xor {x y : SmtTerm} (h : replaceT m bd d t = .xor x y) :
    ∃ a b, t = .xor a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_xor (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_eq {x y : SmtTerm} (h : replaceT m bd d t = .eq x y) :
    ∃ a b, t = .eq a b ∧ x = replaceT m bd (d - 1) a ∧ y = replaceT m bd (d - 1) b :=
  wa_eq (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_bool {b : Bool} (h : replaceT m bd d t = .Boolean b) : t = .Boolean b :=
  wa_bool (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

theorem inv_string {s : native_String} (h : replaceT m bd d t = .String s) : t = .String s :=
  wa_string (rep_inv hbd (fun _ _ e => by cases e) h).2.symm

end

section
variable {d : Nat} (hmi : ∃ c a b, m = .ite c a b)
include hmi

theorem rep_nonite {t : SmtTerm} (ht : ∀ c a b, t ≠ .ite c a b) :
    replaceT m bd d t = withArgsOf t ((argsOf t).map (replaceT m bd (d - 1))) :=
  rep_node fun e => by obtain ⟨c, a, b, rfl⟩ := hmi; exact absurd e (ht c a b)

theorem rep_apply (x y : SmtTerm) :
    replaceT m bd d (.Apply x y) = .Apply (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_and (x y : SmtTerm) :
    replaceT m bd d (.and x y) = .and (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_xor (x y : SmtTerm) :
    replaceT m bd d (.xor x y) = .xor (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_eq (x y : SmtTerm) :
    replaceT m bd d (.eq x y) = .eq (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_bool (b : Bool) : replaceT m bd d (.Boolean b) = .Boolean b := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

theorem rep_string (s : native_String) : replaceT m bd d (.String s) = .String s := by
  rw [rep_nonite hmi (fun _ _ _ e => by cases e)]; rfl

end

theorem rep_ite {d : Nat} {x y z : SmtTerm} (h : SmtTerm.ite x y z = m → d = 0) :
    replaceT m bd d (.ite x y z) =
      .ite (replaceT m bd (d - 1) x) (replaceT m bd (d - 1) y) (replaceT m bd (d - 1) z) := by
  rw [rep_node h]; rfl

theorem ite_of_letVarOf {p : native_String × SmtTerm} (h : letVarOf m = some p) : ∃ c a b, m = .ite c a b := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, e, rfl⟩ := letVarOf_shape h
  exact ⟨_, _, _, rfl⟩

end


/-! ## The readers of the marks on a replacement -/

section
variable {m bd : SmtTerm} (hbd : ∃ s T, bd = .UConst s T) (hmi : ∃ c a b, m = .ite c a b)

/-- `a'` is `a` replaced to some depth up to `d`. -/
def Rt (m bd : SmtTerm) (d : Nat) (a a' : SmtTerm) : Prop := ∃ d' ≤ d, a' = replaceT m bd d' a

theorem Rt.mono {d e : Nat} (h : d ≤ e) {a a' : SmtTerm} (hr : Rt m bd d a a') : Rt m bd e a a' := by
  obtain ⟨d', hd', rfl⟩ := hr
  exact ⟨d', by omega, rfl⟩

include hbd in
/-- A variable of a let on the replacement is one on the source. -/
theorem letVarOf_rep {d : Nat} {t v' : SmtTerm} {x : native_String} (h : letVarOf (replaceT m bd d t) = some (x, v')) :
    ∃ v, letVarOf t = some (x, v) := by
  obtain ⟨y, e, he⟩ := letVarOf_shape h
  obtain ⟨X, a, b, rfl, hX, -, -⟩ := inv_ite hbd he
  obtain ⟨E, T, rfl, hE, hT⟩ := inv_xor hbd hX.symm
  obtain ⟨S1, S2, rfl, h1, h2⟩ := inv_eq hbd hE.symm
  rw [inv_string hbd h1.symm, inv_string hbd h2.symm, inv_bool hbd hT.symm]
  exact ⟨a, rfl⟩

include hmi in
/-- A variable of a let on the source is one on the replacement, away from `m`. -/
theorem letVarOf_rep_fwd {d : Nat} {t v : SmtTerm} {x : native_String} (h : letVarOf t = some (x, v))
    (hne : t = m → d = 0) : ∃ v', letVarOf (replaceT m bd d t) = some (x, v') := by
  obtain ⟨y, e, rfl⟩ := letVarOf_shape h
  rw [rep_ite hne, rep_xor hmi, rep_eq hmi, rep_string hmi, rep_string hmi, rep_bool hmi]
  exact ⟨_, rfl⟩

include hbd hmi in
theorem andParts_rep (d : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd d) (andParts c) (andParts (replaceT m bd d c)) := by
  by_cases hand : ∃ x y, c = .and x y
  · obtain ⟨x, y, rfl⟩ := hand
    rw [rep_and hmi]
    simp only [andParts]
    exact .cons ⟨d - 1, by omega, rfl⟩ (f2_imp (fun _ _ => Rt.mono (by omega)) (andParts_rep (d - 1) y))
  · by_cases htr : c = .Boolean true
    · subst htr; rw [rep_bool hmi]; exact .nil
    · rw [andParts_single (fun x y e => hand ⟨x, y, e⟩) htr, andParts_single (c := replaceT m bd d c)]
      · exact .cons ⟨d, le_rfl, rfl⟩ .nil
      · intro x y e
        obtain ⟨a, b, rfl, -⟩ := inv_and hbd e
        exact hand ⟨a, b, rfl⟩
      · intro e
        exact htr (inv_bool hbd e)
termination_by sizeOf c

include hbd hmi in
theorem letMarks_rep (d : Nat) (c : SmtTerm) :
    List.Forall₂ (Rt m bd d) (letMarks c) (letMarks (replaceT m bd d c)) := by
  by_cases he : ∃ a b, c = .eq a b
  · obtain ⟨a, b, rfl⟩ := he
    rw [rep_eq hmi]
    simp only [letMarks]
    exact .cons ⟨d - 1, by omega, rfl⟩ .nil
  · have hne : ∀ a b, replaceT m bd d c ≠ .eq a b := fun a b e => by
      obtain ⟨x, y, rfl, -⟩ := inv_eq hbd e
      exact he ⟨x, y, rfl⟩
    rw [letMarks_of_not_eq (fun a b e => he ⟨a, b, e⟩), letMarks_of_not_eq hne]
    refine f2_filterMap (fun p p' hr => ?_) (andParts_rep hbd hmi d c)
    obtain ⟨d', hd', rfl⟩ := hr
    by_cases hp : ∃ a b, p = .eq a b
    · obtain ⟨a, b, rfl⟩ := hp
      rw [rep_eq hmi]
      exact .inr ⟨a, _, rfl, rfl, d' - 1, by omega, rfl⟩
    · refine .inl ⟨eqLhs_none (fun a b e => hp ⟨a, b, e⟩), eqLhs_none fun a b e => ?_⟩
      obtain ⟨x, y, rfl, -⟩ := inv_eq hbd e
      exact hp ⟨x, y, rfl⟩

theorem letMarks_uconst (s : native_String) (T : SmtType) : letMarks (.UConst s T) = [] := rfl

include hbd hmi in
/-- A let on the replacement is one on the source, whose marks are replaced. -/
theorem letOf_rep {d : Nat} {t b' : SmtTerm} {ms' : List SmtTerm} (h : letOf (replaceT m bd d t) = some (ms', b')) :
    ∃ ms b, letOf t = some (ms, b) ∧ List.Forall₂ (Rt m bd d) ms ms' ∧ Rt m bd d b b' := by
  obtain ⟨c', e', hu, hc', rfl, hne, hall⟩ := letOf_shape h
  obtain ⟨X, b, e, rfl, hX, hb, -⟩ := inv_ite hbd hu
  obtain ⟨c, T, rfl, hc, hT⟩ := inv_xor hbd hX.symm
  rw [inv_bool hbd hT.symm]
  have hlm := letMarks_rep hbd hmi (d - 1 - 1) c
  rw [← hc] at hlm
  have h1 : letVarOf c = none := by
    cases hv : letVarOf c with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨x, v⟩ := p
      rcases rep_view (m := m) (bd := bd) (d - 1 - 1) c with ⟨-, -, e⟩ | ⟨hcm, -⟩
      · rw [hc, e] at hne
        obtain ⟨s, T, rfl⟩ := hbd
        exact hne (letMarks_uconst s T)
      · obtain ⟨v', hv'⟩ := letVarOf_rep_fwd hmi hv hcm
        rw [← hc, hc'] at hv'
        cases hv'
  have h2 : letMarks c ≠ [] := fun e => hne ((f2_nil_iff hlm).mp e)
  have h3 : ∀ m ∈ letMarks c, (letVarOf m).isSome = true := by
    intro m0 hm0
    obtain ⟨m0', hm0', d', -, rfl⟩ := f2_mem_left hlm hm0
    obtain ⟨⟨x, v'⟩, hv'⟩ := Option.isSome_iff_exists.mp (hall _ hm0')
    obtain ⟨v, hv⟩ := letVarOf_rep hbd hv'
    simp [hv]
  exact ⟨_, _, letOf_mk h1 h2 h3, f2_imp (fun _ _ => Rt.mono (by omega)) hlm, d - 1, by omega, hb⟩

include hbd hmi in
/-- A let on the source none of whose marks is `m` is one on the replacement. -/
theorem letOf_rep_fwd {d : Nat} {t b : SmtTerm} {ms : List SmtTerm} {p : native_String × SmtTerm}
    (hm : letVarOf m = some p) (h : letOf t = some (ms, b)) (hms : m ∉ ms) :
    ∃ ms' b', letOf (replaceT m bd d t) = some (ms', b') := by
  have htm : t ≠ m := by
    rintro rfl
    rw [letOf_of_letVarOf hm] at h
    cases h
  obtain ⟨c, e, rfl, h1, rfl, h2, h3⟩ := letOf_shape h
  rw [rep_ite (fun e => absurd e htm), rep_xor hmi, rep_bool hmi]
  have hlm := letMarks_rep hbd hmi (d - 1 - 1) c
  refine ⟨_, _, letOf_mk ?_ (fun e => h2 ((f2_nil_iff hlm).mpr e)) ?_⟩
  · cases hv : letVarOf (replaceT m bd (d - 1 - 1) c) with
    | none => rfl
    | some q =>
      obtain ⟨x, v'⟩ := q
      obtain ⟨v, hv'⟩ := letVarOf_rep hbd hv
      rw [h1] at hv'
      cases hv'
  · intro m0' hm0'
    obtain ⟨m0, hm0, d', -, rfl⟩ := f2_mem_right hlm hm0'
    obtain ⟨⟨x, v⟩, hv⟩ := Option.isSome_iff_exists.mp (h3 _ hm0)
    obtain ⟨v', hv'⟩ := letVarOf_rep_fwd (bd := bd) (d := d') hmi hv (fun e => absurd (e ▸ hm0) hms)
    rw [hv']; rfl

include hbd hmi in
/-- A mark on the replacement is one on the source. -/
theorem markOf_rep {d : Nat} {t b' : SmtTerm} (h : markOf (replaceT m bd d t) = some b') :
    ∃ b, markOf t = some b ∧ Rt m bd d b b' := by
  generalize hu : replaceT m bd d t = u at h
  unfold markOf at h
  split at h
  · cases h
    obtain ⟨X, a, b, rfl, hX, ha, -⟩ := inv_ite hbd hu
    obtain ⟨c, F, rfl, -, hF⟩ := inv_xor hbd hX.symm
    rw [inv_bool hbd hF.symm]
    exact ⟨a, rfl, d - 1, by omega, ha⟩
  · split at h
    · cases h
      rename_i hcond
      obtain ⟨X, a, b, rfl, hX, ha, -⟩ := inv_ite hbd hu
      obtain ⟨c, T, rfl, -, hT⟩ := inv_xor hbd hX.symm
      rw [inv_bool hbd hT.symm] at hu ⊢
      refine ⟨a, ?_, d - 1, by omega, ha⟩
      rw [markOf_true, ite_eq_left]
      rw [← hu] at hcond
      rcases Bool.or_eq_true_iff.mp hcond with hc | hc
      · obtain ⟨⟨x, v'⟩, hv'⟩ := Option.isSome_iff_exists.mp hc
        obtain ⟨v, hv⟩ := letVarOf_rep hbd hv'
        simp [hv]
      · obtain ⟨⟨ms', b''⟩, hl⟩ := Option.isSome_iff_exists.mp hc
        obtain ⟨ms, b0, hl', -⟩ := letOf_rep hbd hmi hl
        simp [hl']
    · cases h
  · cases h

include hbd hmi in
/-- A mark on the source is one on the replacement, away from `m`, where no let lists `m` among its marks. -/
theorem markOf_rep_fwd {d : Nat} {t b : SmtTerm} {p : native_String × SmtTerm} (hm : letVarOf m = some p)
    (h : markOf t = some b) (hne : t = m → d = 0) (hns : ∀ ms b, letOf t = some (ms, b) → m ∉ ms) :
    ∃ b', markOf (replaceT m bd d t) = some b' := by
  unfold markOf at h
  split at h
  · rw [rep_ite hne, rep_xor hmi, rep_bool hmi]
    exact ⟨_, rfl⟩
  · split at h
    · rename_i c b0 e0 hcond
      have key : ((letVarOf (replaceT m bd d (.ite (.xor c (.Boolean true)) b0 e0))).isSome ||
          (letOf (replaceT m bd d (.ite (.xor c (.Boolean true)) b0 e0))).isSome) = true := by
        rcases Bool.or_eq_true_iff.mp hcond with hc | hc
        · obtain ⟨⟨x, v⟩, hv⟩ := Option.isSome_iff_exists.mp hc
          obtain ⟨v', hv'⟩ := letVarOf_rep_fwd hmi hv hne
          rw [hv']; rfl
        · obtain ⟨⟨ms, b1⟩, hl⟩ := Option.isSome_iff_exists.mp hc
          obtain ⟨ms', b', hl'⟩ := letOf_rep_fwd hbd hmi hm hl (hns _ _ hl)
          rw [hl']; simp
      rw [rep_ite hne, rep_xor hmi, rep_bool hmi] at key ⊢
      rw [markOf_true, ite_eq_left key]
      exact ⟨_, rfl⟩
    · cases h
  · cases h

include hbd hmi in
/-- An `ite` on the replacement that is no mark is none on the source, where no let lists `m` among its
marks. -/
theorem markOf_rep_none {d : Nat} {t x a b : SmtTerm} {p : native_String × SmtTerm} (hm : letVarOf m = some p)
    (ht : replaceT m bd d t = .ite x a b) (hmk : markOf (.ite x a b) = none)
    (hns : ∀ ms b, letOf t = some (ms, b) → m ∉ ms) : markOf t = none := by
  have hne := (rep_inv hbd (fun _ _ e => by cases e) ht).1
  cases hmt : markOf t with
  | none => rfl
  | some b0 =>
    obtain ⟨b', hb'⟩ := markOf_rep_fwd hbd hmi hm hmt hne hns
    rw [ht, hmk] at hb'
    cases hb'

include hbd in
/-- An assumption on the replacement is one on the source. -/
theorem assumeOf_rep {d : Nat} {t c' b' : SmtTerm} (h : assumeOf (replaceT m bd d t) = some (c', b')) :
    ∃ c b, assumeOf t = some (c, b) ∧ Rt m bd d c c' := by
  generalize hu : replaceT m bd d t = u at h
  unfold assumeOf at h
  split at h
  · cases h
    obtain ⟨X, a, b, rfl, hX, -, -⟩ := inv_ite hbd hu
    obtain ⟨c, F, rfl, hc, hF⟩ := inv_xor hbd hX.symm
    rw [inv_bool hbd hF.symm]
    exact ⟨c, a, rfl, d - 1 - 1, by omega, hc⟩
  · cases h

end


/-! ## Calls on a replacement -/

section
variable {m bd : SmtTerm} (hbd : ∃ s T, bd = .UConst s T) (hmi : ∃ c a b, m = .ite c a b)

include hbd hmi in
/-- The chain of applications of a replaced call is that of the source, or ends at `bd`. -/
theorem spine_rep (n : Nat) (f : SmtTerm) (h : isCall (replaceT m bd n f) = true) :
    spine (replaceT m bd n f) = spine f ∨ (spine (replaceT m bd n f)).1 = bd := by
  by_cases hap : ∃ g x, f = .Apply g x
  · obtain ⟨g, x, rfl⟩ := hap
    rw [rep_apply hmi] at h ⊢
    simp only [isCall] at h
    rcases spine_rep (n - 1) g h with e | e
    · left; simp only [spine, e]
    · right; simp only [spine]; exact e
  · rcases rep_view (m := m) (bd := bd) n f with ⟨-, -, e⟩ | ⟨-, e⟩
    · right; rw [e]; obtain ⟨s, T, rfl⟩ := hbd; rfl
    · left
      rw [e] at h ⊢
      cases f <;> simp [withArgsOf, argsOf, isCall] at h hap ⊢
termination_by sizeOf f

include hbd hmi in
/-- **A replaced call is a call of the source**, where `bd` heads no call. -/
theorem call_rep {o : Ops} (hO : Hyp o) (hbh : Headless o bd) {d : Nat} {t : SmtTerm}
    (h : o.call (replaceT m bd d t) = true) : o.call t = true := by
  obtain ⟨f', a', hfa, hf'⟩ := hO.callApp _ h
  obtain ⟨f, a, rfl, rfl, rfl⟩ := inv_apply hbd hfa
  rw [hfa] at h
  rcases spine_rep hbd hmi (d - 1) f hf' with e | e
  · rw [hO.callHead f a _ _ e.symm]; exact h
  · rw [hbh _ _ e] at h; cases h

end

/-! ## Paths on a replacement -/

section
variable {o : Ops} {m bd : SmtTerm}

/-- **A path on the replacement is the replacement of a path on the source**, for any property `P` of the
subterms of the source that going down keeps (`hsub`), that excludes the lets listing `m` among their marks
(`hlet`), and under which a replaced call is a call of the source (`hcall`): a path `WithinA L' k top t' s'` to a
call `s'`, in `t' = replaceT m bd d t`, is the replacement `s' = replaceT m bd d' s` (`d' ≤ d`) of a path
`WithinA L k top t s` to a call `s`, whose literals are those of `L'` before the replacement (`ReplL`, given by
`hR`). `m` marks the value of a let variable (`letVarOf`) and `bd` is a symbol. -/
theorem withinA_gen {x : native_String} {v : SmtTerm} (hm : letVarOf m = some (x, v))
    (hbd : ∃ s T, bd = .UConst s T) (hR : ∀ d u, Repl o u (replaceT m bd d u)) (P : SmtTerm → Prop)
    (hsub : ∀ {t u}, P t → SubIn t u → P u) (hlet : ∀ {t}, P t → ∀ ms b, letOf t = some (ms, b) → m ∉ ms)
    (hcall : ∀ {d t}, P t → o.call (replaceT m bd d t) = true → o.call t = true)
    {L' : List (SmtTerm × Bool)} {k top : Bool} {t' s' : SmtTerm} (h : WithinA L' k top t' s')
    (hc : o.call s' = true) :
    ∀ {d : Nat} {t : SmtTerm}, replaceT m bd d t = t' → P t →
      ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ d' ≤ d, s' = replaceT m bd d' s) ∧ o.call s = true := by
  have hmi := ite_of_letVarOf hm
  have cons : ∀ {L : List (SmtTerm × Bool)} {d : Nat} {x₀ : SmtTerm} {b : Bool},
      (replaceT m bd d x₀, b) ∈ L' → ReplL o L L' → ReplL o ((x₀, b) :: L) L' := by
    intro L d x₀ b hx hL l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, hx, hR _ _, rfl⟩
    · exact hL l hl
  have sub : ∀ {L : List (SmtTerm × Bool)} {l : SmtTerm × Bool}, ∀ y ∈ L, y ∈ l :: L :=
    fun y hy => List.mem_cons_of_mem _ hy
  revert hc
  induction h with
  | here =>
    intro hc d t ht hn
    exact ⟨[], t, (fun l hl => by cases hl), .here, ⟨d, le_rfl, ht.symm⟩, hcall hn (ht ▸ hc)⟩
  | fn _ ih =>
    intro hc d t ht hn
    obtain ⟨f₀, a₀, rfl, rfl, rfl⟩ := inv_apply hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .fn hw, ⟨d', by omega, hs⟩, hcs⟩
  | arg _ ih =>
    intro hc d t ht hn
    obtain ⟨f₀, a₀, rfl, rfl, rfl⟩ := inv_apply hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .arg hw, ⟨d', by omega, hs⟩, hcs⟩
  | mark hmk _ ih =>
    intro hc d t ht hn
    rw [← ht] at hmk
    obtain ⟨b₀, hb₀, d₁, hd₁, rfl⟩ := markOf_rep hbd hmi hmk
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (markOf_arg hb₀) .refl))
    exact ⟨L, s, hL, .mark hb₀ hw, ⟨d', by omega, hs⟩, hcs⟩
  | iteCond hmk _ ih =>
    intro hc d t ht hn
    have hmt := markOf_rep_none hbd hmi hm ht hmk (hlet hn)
    obtain ⟨x₀, a₀, b₀, rfl, rfl, rfl, rfl⟩ := inv_ite hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .iteCond hmt hw, ⟨d', by omega, hs⟩, hcs⟩
  | iteThen hmk hx _ ih =>
    intro hc d t ht hn
    have hmt := markOf_rep_none hbd hmi hm ht hmk (hlet hn)
    obtain ⟨x₀, a₀, b₀, rfl, rfl, rfl, rfl⟩ := inv_ite hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL, .iteThen hmt List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | iteElse hmk hx _ ih =>
    intro hc d t ht hn
    have hmt := markOf_rep_none hbd hmi hm ht hmk (hlet hn)
    obtain ⟨x₀, a₀, b₀, rfl, rfl, rfl, rfl⟩ := inv_ite hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL, .iteElse hmt List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | andL _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_and hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .andL hw, ⟨d', by omega, hs⟩, hcs⟩
  | andR hx _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_and hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL, .andR List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | orL _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_or hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .orL hw, ⟨d', by omega, hs⟩, hcs⟩
  | orR hx _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_or hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL, .orR List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | impL _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_imp hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨L, s, hL, .impL hw, ⟨d', by omega, hs⟩, hcs⟩
  | impR hx _ ih =>
    intro hc d t ht hn
    obtain ⟨x₀, y₀, rfl, rfl, rfl⟩ := inv_imp hbd ht
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg (by simp [argsOf]) .refl))
    exact ⟨_, s, cons hx hL, .impR List.mem_cons_self (hw.mono sub), ⟨d', by omega, hs⟩, hcs⟩
  | op ha _ ih =>
    intro hc d t ht hn
    rcases rep_view (m := m) (bd := bd) d t with ⟨-, -, e⟩ | ⟨-, e⟩
    · rw [e] at ht
      subst ht
      obtain ⟨s₀, T, rfl⟩ := hbd
      simp [entered, argsOf] at ha
    · rw [e] at ht
      subst ht
      have ho := ownRule_of_entered ha
      rw [ownRule_withArgsOf] at ho
      have ha' := entered_sub_argsOf ha
      rw [argsOf_withArgsOf _ _ (by simp)] at ha'
      obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (.arg ha₀ .refl))
      exact ⟨L, s, hL, .op (mem_entered ho ha₀) hw, ⟨d', by omega, hs⟩, hcs⟩
  | cond ha _ ih =>
    intro hc d t ht hn
    rw [← ht] at ha
    obtain ⟨c₀, b₀, ha₀, d₁, hd₁, rfl⟩ := assumeOf_rep hbd ha
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (assumeOf_sub ha₀))
    exact ⟨L, s, hL, .cond ha₀ hw, ⟨d', by omega, hs⟩, hcs⟩
  | letVal hl hmm _ ih =>
    intro hc d t ht hn
    rw [← ht] at hl
    obtain ⟨ms₀, b₀, hl₀, hf, -⟩ := letOf_rep hbd hmi hl
    obtain ⟨m₀, hm₀, d₁, hd₁, rfl⟩ := f2_mem_right hf hmm
    obtain ⟨L, s, hL, hw, ⟨d', hd', hs⟩, hcs⟩ := ih hc rfl (hsub hn (letOf_sub hl₀ hm₀))
    exact ⟨L, s, hL, .letVal hl₀ hm₀ hw, ⟨d', by omega, hs⟩, hcs⟩


theorem ns_let {x : native_String} {v t : SmtTerm} (hm : letVarOf m = some (x, v)) (hn : NoShadow x t) :
    ∀ ms b, letOf t = some (ms, b) → m ∉ ms :=
  fun ms b hl hmem => hn _ .refl ms b hl m hmem v hm

/-- `withinA_gen` where `bd` heads no call (`Headless`). -/
theorem withinA_rep (hO : Hyp o) {x : native_String} {v : SmtTerm} (hm : letVarOf m = some (x, v))
    (hbd : ∃ s T, bd = .UConst s T) (hbh : Headless o bd) (hR : ∀ d u, Repl o u (replaceT m bd d u))
    {L' : List (SmtTerm × Bool)} {k top : Bool} {t' s' : SmtTerm} (h : WithinA L' k top t' s')
    (hc : o.call s' = true) :
    ∀ {d : Nat} {t : SmtTerm}, replaceT m bd d t = t' → NoShadow x t →
      ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ d' ≤ d, s' = replaceT m bd d' s) ∧ o.call s = true :=
  withinA_gen hm hbd hR (NoShadow x) (fun hn hs => ns_sub hn hs) (fun hn => ns_let hm hn)
    (fun _ h => call_rep hbd (ite_of_letVarOf hm) hO hbh h) h hc

/-- No application of `t` has a mark as its function. -/
def AppsUnmarked (t : SmtTerm) : Prop := ∀ u, SubIn t u → ∀ f a, u = .Apply f a → markOf f = none

theorem AppsUnmarked.sub {t u : SmtTerm} (h : AppsUnmarked t) (hs : SubIn t u) : AppsUnmarked u :=
  fun w hw => h w (subIn_trans hs hw)

theorem markOf_of_letVarOf {t : SmtTerm} {p : native_String × SmtTerm} (h : letVarOf t = some p) :
    markOf t ≠ none := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, e, rfl⟩ := letVarOf_shape h
  simp [markOf, letVarOf]

/-- The chain of applications of a replaced call is that of the source, where no application of the source
has a mark as its function, and `f` is no mark. -/
theorem spine_rep_unmarked (hbd : ∃ s T, bd = .UConst s T) {p : native_String × SmtTerm}
    (hm : letVarOf m = some p) (n : Nat) (f : SmtTerm) (hf : markOf f = none) (ha : AppsUnmarked f)
    (h : isCall (replaceT m bd n f) = true) : spine (replaceT m bd n f) = spine f := by
  have hmi := ite_of_letVarOf hm
  by_cases hap : ∃ g x, f = .Apply g x
  · obtain ⟨g, x, rfl⟩ := hap
    rw [rep_apply hmi] at h ⊢
    simp only [isCall] at h
    have e := spine_rep_unmarked hbd hm (n - 1) g (ha _ .refl g x rfl)
      (ha.sub (.arg (by simp [argsOf]) .refl)) h
    simp only [spine, e]
  · rcases rep_view (m := m) (bd := bd) n f with ⟨rfl, -, -⟩ | ⟨-, e⟩
    · exact absurd hf (markOf_of_letVarOf hm)
    · rw [e] at h ⊢
      cases f <;> simp [withArgsOf, argsOf, isCall] at h hap ⊢
termination_by sizeOf f

/-- **A replaced call is a call of the source**, where no application of the source has a mark as its
function. -/
theorem call_rep_unmarked (hO : Hyp o) (hbd : ∃ s T, bd = .UConst s T) {p : native_String × SmtTerm}
    (hm : letVarOf m = some p) {d : Nat} {t : SmtTerm} (ha : AppsUnmarked t)
    (h : o.call (replaceT m bd d t) = true) : o.call t = true := by
  obtain ⟨f', a', hfa, hf'⟩ := hO.callApp _ h
  obtain ⟨f, a, rfl, rfl, rfl⟩ := inv_apply hbd hfa
  rw [hfa] at h
  have e := spine_rep_unmarked hbd hm (d - 1) f (ha _ .refl f a rfl)
    (ha.sub (.arg (by simp [argsOf]) .refl)) hf'
  rw [hO.callHead f a _ _ e.symm]; exact h

/-- `withinA_gen` where no application of the source has a mark as its function (`AppsUnmarked`). -/
theorem withinA_rep_unmarked (hO : Hyp o) {x : native_String} {v : SmtTerm} (hm : letVarOf m = some (x, v))
    (hbd : ∃ s T, bd = .UConst s T) (hR : ∀ d u, Repl o u (replaceT m bd d u))
    {L' : List (SmtTerm × Bool)} {k top : Bool} {t' s' : SmtTerm} (h : WithinA L' k top t' s')
    (hc : o.call s' = true) :
    ∀ {d : Nat} {t : SmtTerm}, replaceT m bd d t = t' → NoShadow x t → AppsUnmarked t →
      ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ d' ≤ d, s' = replaceT m bd d' s) ∧ o.call s = true :=
  fun ht hn ha => withinA_gen hm hbd hR (fun t => NoShadow x t ∧ AppsUnmarked t)
    (fun hp hs => ⟨ns_sub hp.1 hs, hp.2.sub hs⟩) (fun hp => ns_let hm hp.1)
    (fun hp h => call_rep_unmarked hO hbd hm hp.2 h) h hc ht ⟨hn, ha⟩

end

end LetsPaths

open LetsPaths in
/-- **Paths through the replaced value of a let variable**: where `recLets` replaced the marked value `m` of the
variable `x` (`letVarOf`) by what it binds it to (`LetBd`, where it made the value `re` of `v`), a path
`WithinA L' k top (replaceT m bd j t) s'` to a call `s'` comes from a path `WithinA L k top t s` to a call `s`
with `s' = replaceT m bd j' s` for some `j' ≤ j`, whose literals `L` are those of `L'` before the replacement
(`ReplL`). `t` rebinds no variable of the name `x` (`NoShadow`), and `bd` heads no call (`Headless`, which
`Hyp.freshHead` gives for a fresh `lt` symbol). -/
theorem withinA_replaceT {o : Ops} (hO : Hyp o) {m v re bd : SmtTerm} {x : native_String}
    (hm : letVarOf m = some (x, v)) (hv : Out o v re) (hb : LetBd o re bd) (hbh : Headless o bd)
    {L' : List (SmtTerm × Bool)} {k top : Bool} {j : Nat} {t s' : SmtTerm}
    (h : WithinA L' k top (replaceT m bd j t) s') (hc : o.call s' = true) (hn : NoShadow x t) :
    ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ j' ≤ j, s' = replaceT m bd j' s) ∧ o.call s = true := by
  have hbd : ∃ s T, bd = .UConst s T := by
    rcases hb with ⟨rfl, s, T, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨s, T, rfl⟩
    · exact hO.freshLeaf n "lt" _
  exact withinA_rep hO hm hbd hbh (fun _ _ => .step .refl hm hv hb) h hc rfl hn


open LetsPaths in
/-- `withinA_replaceT` where no application of `t` has a mark as its function (which `TameAt` asks), in place
of `bd` heading no call. -/
theorem withinA_replaceT_unmarked {o : Ops} (hO : Hyp o) {m v re bd : SmtTerm} {x : native_String}
    (hm : letVarOf m = some (x, v)) (hv : Out o v re) (hb : LetBd o re bd)
    {L' : List (SmtTerm × Bool)} {k top : Bool} {j : Nat} {t s' : SmtTerm}
    (h : WithinA L' k top (replaceT m bd j t) s') (hc : o.call s' = true) (hn : NoShadow x t)
    (hf : ∀ u, SubIn t u → ∀ f a, u = .Apply f a → markOf f = none) :
    ∃ L s, ReplL o L L' ∧ WithinA L k top t s ∧ (∃ j' ≤ j, s' = replaceT m bd j' s) ∧ o.call s = true := by
  have hbd : ∃ s T, bd = .UConst s T := by
    rcases hb with ⟨rfl, s, T, rfl⟩ | ⟨n, rfl⟩
    · exact ⟨s, T, rfl⟩
    · exact hO.freshLeaf n "lt" _
  exact withinA_rep_unmarked hO hm hbd (fun _ _ => .step .refl hm hv hb) h hc rfl hn hf

end Inox.Rules.Coverage.Gen
