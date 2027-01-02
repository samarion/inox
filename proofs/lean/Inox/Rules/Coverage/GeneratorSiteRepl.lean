/- Copyright 2009-2026 EPFL, Lausanne -/
module
public import Inox.Rules.Coverage.GeneratorExpand
public import Inox.Rules.Coverage.GeneratorAccept
import all Inox.Semantics
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp

@[expose] public section

/-!
# Sites below replaced lets

A site of `SiteA` is a call of the source with the marked values of let variables replaced by the symbols that
the generator binds the variables to (`Repl`). Through a view `v` that is a substitution and maps each such
symbol to the view of the plain value, the plain forms of the replaced terms are those of the source
(`plain_repl`), so `site_red_ext` holds of them with `v fi = v (plainOf s)` (`siteA_red_ext`).
-/

namespace Inox.Rules.Coverage.Gen

open SmtEval Smtm Inox Inox.Fresh Inox.Bridge

namespace Sites

set_option linter.internalConstructors false in
/-- A substitution of a node depends only on the substitutions of its operands. -/
theorem substSmt_withArgsOf_congr (σ : List (native_String × SmtType × SmtTerm)) (t : SmtTerm)
    {as as' : List SmtTerm} (h : ∀ i, substSmt σ (as.getD i .None) = substSmt σ (as'.getD i .None)) :
    substSmt σ (withArgsOf t as) = substSmt σ (withArgsOf t as') := by
  cases t <;> simp only [withArgsOf, substSmt, h 0, h 1, h 2]

open LetsPaths in
/-- **The replacement of a marked let value by a symbol that the view maps to the view of the plain value keeps
the view of the plain form**, where no let in the term lists the mark among its own. -/
theorem plain_rt {σ : List (native_String × SmtType × SmtTerm)} {m bd : SmtTerm} {p : native_String × SmtTerm}
    (hm : letVarOf m = some p) (hbd : ∃ s T, bd = .UConst s T) (hv : substSmt σ bd = substSmt σ (plainOf m)) :
    ∀ (d : Nat) (t : SmtTerm), (∀ u, SubIn t u → ∀ ms b, letOf u = some (ms, b) → m ∉ ms) →
      substSmt σ (plainOf (replaceT m bd d t)) = substSmt σ (plainOf t)
  | d, t, hns => by
    have hmi : ∃ c a b, m = .ite c a b := LetsTame.ite_of_letVarOf (by simp [hm])
    rcases rep_view (m := m) (bd := bd) d t with ⟨rfl, -, e⟩ | ⟨hne, e⟩
    · rw [e]
      obtain ⟨s, T, rfl⟩ := hbd
      rw [plainOf_none (by simp [markOf])]
      exact hv
    · cases hmt : markOf t with
      | some b =>
        obtain ⟨b', hb'⟩ := markOf_rep_fwd hbd hmi hm hmt hne (fun ms b hl => hns t .refl ms b hl)
        obtain ⟨b0, hb0, d', -, rfl⟩ := markOf_rep hbd hmi hb'
        rw [hmt] at hb0
        cases hb0
        rw [plainOf_mark hb', plainOf_mark hmt]
        exact plain_rt hm hbd hv d' b (fun u hu => hns u (.arg (markOf_mem_argsOf hmt) hu))
      | none =>
        have hmr : markOf (replaceT m bd d t) = none := by
          cases h : markOf (replaceT m bd d t) with
          | none => rfl
          | some b' =>
            obtain ⟨b0, hb0, -⟩ := markOf_rep hbd hmi h
            rw [hmt] at hb0
            cases hb0
        rw [plainOf_none hmr, plainOf_none hmt, e, argsOf_withArgsOf _ _ (by simp), withArgsOf_withArgsOf,
          List.map_map]
        apply substSmt_withArgsOf_congr
        intro i
        by_cases hi : i < (argsOf t).length
        · have ha : (argsOf t)[i] ∈ argsOf t := List.getElem_mem hi
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
            Option.map_some, Option.getD_some, Function.comp_apply]
          exact plain_rt hm hbd hv (d - 1) _ (fun u hu => hns u (.arg ha hu))
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (by omega : (argsOf t).length ≤ i),
            Option.map_none, Option.getD_none]
termination_by _ t => sizeOf t
decreasing_by
  all_goals first | exact markOf_lt hmt | exact argsOf_lt ha

open LetsPaths in
/-- The replacement of a mark leaves a term without marks as it is. -/
theorem rt_unmarked {m bd : SmtTerm} (hm : markOf m ≠ none) :
    ∀ (d : Nat) {t : SmtTerm}, Unmarked t → replaceT m bd d t = t
  | d, t, .mk ht ha => by
    rcases rep_view (m := m) (bd := bd) d t with ⟨rfl, -, -⟩ | ⟨-, e⟩
    · exact absurd ht hm
    · rw [e]
      conv => rhs; rw [← withArgsOf_argsOf t]
      congr 1
      conv => rhs; rw [← List.map_id (argsOf t)]
      exact List.map_congr_left fun a h => rt_unmarked hm (d - 1) (ha a h)
termination_by _ t => sizeOf t
decreasing_by exact argsOf_lt ‹_›

open LetsPaths in
/-- **A replaced term without marks is the source term**: a term without marks has no marked let value to
replace. -/
theorem Repl.eq_of_unmarked {o : Ops} {x y : SmtTerm} (h : Repl o x y) (hx : Unmarked x) : y = x := by
  induction h with
  | refl => rfl
  | step _ hm _ _ _ ih =>
    rw [ih]
    exact rt_unmarked (markOf_of_letVarOf hm) _ hx

/-- **A site of `SiteA` is a site of `Site`** in a source without calls in the conditions of its assumptions,
where the calls and the literals of the ways to them have no marks (`KeptWays`, which the check's consumers of
sites ask): the generator's call and literals are then those of the source. -/
theorem SiteA.site_of_kept {o : Ops} {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm} (hA : AsmFree o e₀)
    (hkept : KeptWays o e₀) (h : SiteA o start e₀ P g fi) : Site o start e₀ P g fi := by
  obtain ⟨L, L', s, s', hL, hr, hw, hs, hc, -, as, has, hfi⟩ := h.site hA
  obtain ⟨U, hU, hwu⟩ := Within.used hw
  have hs' : s' = s := hs.eq_of_unmarked (hkept L s hw hc).2.2
  rw [hs'] at has hfi
  have hUL' : ∀ l ∈ U, l ∈ L' := fun l hl => by
    obtain ⟨l', hl', hrl, hb⟩ := hr l (hU l hl)
    have := hrl.eq_of_unmarked ((hkept L s hw hc).1 U hwu l hl).2.1
    obtain ⟨x, b⟩ := l
    obtain ⟨x', b'⟩ := l'
    simp only at this hb
    subst this hb
    exact hl'
  exact ⟨L', s, hL, hwu.within.mono hUL', hc, as, has, hfi⟩

/-- **Through a view that maps what the generator binds each let variable to to the view of its plain value,
the replaced term has the plain form of the source** (`plain_rt` at each step of `Repl`). -/
theorem Repl.plain_view {o : Ops} (hO : Hyp o) {σ : List (native_String × SmtType × SmtTerm)}
    (hv : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd →
      substSmt σ bd = substSmt σ (plainOf m))
    {x y : SmtTerm} (h : Repl o x y) : substSmt σ (plainOf y) = substSmt σ (plainOf x) := by
  induction h with
  | refl => rfl
  | @step y m v re bd nm k _ hm hre hbd hns ih =>
    have hbc : ∃ s T, bd = .UConst s T := by
      rcases hbd with ⟨rfl, h⟩ | ⟨n, rfl⟩
      · exact h
      · exact hO.freshLeaf n "lt" _
    rw [plain_rt hm hbc (hv m nm v re bd hm hre hbd) k y hns, ih]

/-- **A site of `SiteA`, through a view that maps what the generator binds each let variable to to the view of
its plain value**: a call of the source under the literals of the path, whose replaced call `s'` has the view of
its plain form, and so, where the arguments of `s'` are kept and `s'` has no marks, the call that the site gives
has it. So a call whose arguments are let variables, with calls in their values, is at such a site: the
generator replaces the marks of the variables by the symbols that it binds them to. -/
theorem SiteA.view_of_kept {o : Ops} (hO : Hyp o) {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm}
    (hA : AsmFree o e₀) (hkept : KeptWays o e₀) {σ : List (native_String × SmtType × SmtTerm)}
    (hv : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd →
      substSmt σ bd = substSmt σ (plainOf m))
    (h : SiteA o start e₀ P g fi) :
    ∃ L' s s', PathLits o start P g L' ∧ Within L' true e₀ s ∧ o.call s = true ∧ Repl o s s' ∧
      substSmt σ (plainOf s') = substSmt σ (plainOf s) ∧
      ((∀ a ∈ argsOf s', ∀ fs, Keep o fs a) → Unmarked s' → substSmt σ fi = substSmt σ (plainOf s)) := by
  obtain ⟨L, L', s, s', hL, hr, hw, hs, hc, -, as, has, hfi⟩ := h.site hA
  obtain ⟨U, hU, hwu⟩ := Within.used hw
  have hUL' : ∀ l ∈ U, l ∈ L' := fun l hl => by
    obtain ⟨l', hl', hrl, hb⟩ := hr l (hU l hl)
    have := hrl.eq_of_unmarked ((hkept L s hw hc).1 U hwu l hl).2.1
    obtain ⟨x, b⟩ := l
    obtain ⟨x', b'⟩ := l'
    simp only at this hb
    subst this hb
    exact hl'
  have hpv := hs.plain_view hO hv
  refine ⟨L', s, s', hL, hwu.within.mono hUL', hc, hs, hpv, fun hk hu => ?_⟩
  rw [hfi, site_call_keep has hk, ← hpv, plainOf_unmarked hu]

/-- The replaced call `s'` of a site has all the marks of its arguments replaced: it has no marks, and its
arguments are kept (`Keep`), as the symbols that the generator binds let variables to are. -/
def ReplDone (o : Ops) (s' : SmtTerm) : Prop := Unmarked s' ∧ ∀ a ∈ argsOf s', ∀ fs, Keep o fs a

/-- A site of `SiteA` whose replaced call has all the marks of its arguments replaced (`ReplDone`). -/
def SiteR (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) (g fi : SmtTerm) : Prop :=
  ∃ L L' s s' k, PathLits o start P g L' ∧ ReplL o L L' ∧ WithinA L k true e₀ s ∧ Repl o s s' ∧ o.call s = true ∧
    o.call s' = true ∧ ReplDone o s' ∧ ∃ as, List.Forall₂ (Out o) (argsOf s') as ∧ fi = withArgsOf s' as

/-- **Open premise, to prove on the generator's side**: the sites of the generator's run have the marks of the
arguments of their calls replaced, where the calls are below the lets of the marks. -/
def SiteAReplaced (o : Ops) (start e₀ : SmtTerm) (P : List PathRow) : Prop :=
  ∀ g fi, SiteA o start e₀ P g fi → SiteR o start e₀ P g fi

/-- **A site whose replaced call has the marks of its arguments replaced, through a view that maps what the
generator binds each let variable to to the view of its plain value**: the call that the site gives has the view
of the plain form of a call of the source under the literals of the path. So a call whose arguments are let
variables, with calls in their values, is reached: `KeptCalls` is asked of the replaced call only. -/
theorem SiteR.view_of_kept {o : Ops} (hO : Hyp o) {start e₀ : SmtTerm} {P : List PathRow} {g fi : SmtTerm}
    (hA : AsmFree o e₀) (hkept : KeptWays o e₀) {σ : List (native_String × SmtType × SmtTerm)}
    (hv : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd →
      substSmt σ bd = substSmt σ (plainOf m))
    (h : SiteR o start e₀ P g fi) :
    ∃ L' s, PathLits o start P g L' ∧ Within L' true e₀ s ∧ o.call s = true ∧
      substSmt σ fi = substSmt σ (plainOf s) := by
  obtain ⟨L, L', s, s', k, hL, hr, hw, hs, hc, -, ⟨hu, hk⟩, as, has, hfi⟩ := h
  have hk0 := WithinA.no_cond hw hc hA
  subst hk0
  obtain ⟨U, hU, hwu⟩ := Within.used hw.within
  have hUL' : ∀ l ∈ U, l ∈ L' := fun l hl => by
    obtain ⟨l', hl', hrl, hb⟩ := hr l (hU l hl)
    have := hrl.eq_of_unmarked ((hkept _ s hw.within hc).1 U hwu l hl).2.1
    obtain ⟨x, b⟩ := l
    obtain ⟨x', b'⟩ := l'
    simp only at this hb
    subst this hb
    exact hl'
  refine ⟨L', s, hL, hwu.within.mono hUL', hc, ?_⟩
  rw [hfi, site_call_keep has hk, ← hs.plain_view hO hv, plainOf_unmarked hu]

/-! ## Arguments that are kept except at replaced `let` marks -/

/-- A constant has no marks. -/
theorem unmarked_uconst (s : native_String) (T : SmtType) : Unmarked (.UConst s T) :=
  .mk rfl (by simp [argsOf])

/-- A constant is kept by `rec` whatever the facts, where constants aren't special. -/
theorem keep_uconst {o : Ops} (hO : Hyp o) (hsp : ∀ s T, o.special (.UConst s T) = false)
    (s : native_String) (T : SmtType) (fs : List SmtTerm) : Keep o fs (.UConst s T) :=
  .op (hsp s T) rfl rfl rfl
    ⟨by cases h : o.quotEq (.UConst s T)
        · rfl
        · obtain ⟨_, _, hc⟩ := hO.quotEqEq _ h; cases hc,
     hO.noQuotArg _, hO.noClass _, hO.noInv _,
     by cases h : o.truthOf (.UConst s T)
        · rfl
        · obtain ⟨_, _, hc⟩ := hO.truthApp _ (by simp [h]); cases hc⟩
    (by simp [argsOf])

/-- Replacing an `ite` leaves any term without `ite` subterms unchanged. -/
private theorem rt_eq_of_no_ite {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y) :
    ∀ (k : Nat) {t : SmtTerm}, (∀ u, SubIn t u → ∀ c x y, u ≠ .ite c x y) → replaceT m bd k t = t
  | 0, _, _ => rfl
  | k + 1, t, hni => by
    have hne : t ≠ m := by obtain ⟨c, x, y, rfl⟩ := hm; exact hni _ .refl c x y
    rcases rep_view (m := m) (bd := bd) (k + 1) t with ⟨rfl, -, -⟩ | ⟨-, e⟩
    · exact absurd rfl hne
    · rw [e]
      have hargs : (argsOf t).map (replaceT m bd k) = argsOf t := by
        conv => rhs; rw [← List.map_id (argsOf t)]
        exact List.map_congr_left fun a ha => rt_eq_of_no_ite hm k fun u hu => hni u (.arg ha hu)
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      rw [hsub, hargs, withArgsOf_argsOf]

/-- Replacing an `ite` mark in another `let` mark keeps it a `let` mark. -/
private theorem letVarOf_withArgs_rt {m bd t : SmtTerm} (hm : ∃ c x y, m = .ite c x y) {nm : native_String}
    {v : SmtTerm} (hv : letVarOf t = some (nm, v)) (k : Nat) :
    ∃ v', letVarOf (withArgsOf t ((argsOf t).map (replaceT m bd k))) = some (nm, v') := by
  unfold letVarOf at hv
  split at hv
  · cases hv
    rename_i y w
    have hc : replaceT m bd k (.xor (.eq (.String nm) (.String y)) (.Boolean true)) =
        .xor (.eq (.String nm) (.String y)) (.Boolean true) :=
      rt_eq_of_no_ite hm k fun u hu c x z he => by
        subst he
        cases hu with
        | arg ha hu =>
          simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · cases hu with
            | arg ha hu =>
              simp only [argsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl <;> (cases hu with | arg ha _ => simp [argsOf] at ha)
          · cases hu with | arg ha _ => simp [argsOf] at ha
    refine ⟨replaceT m bd k v, ?_⟩
    show letVarOf (.ite (replaceT m bd k (.xor (.eq (.String nm) (.String y)) (.Boolean true)))
      (replaceT m bd k v) (replaceT m bd k w)) = some (nm, replaceT m bd k v)
    rw [hc]
    rfl
  · cases hv

/-- Replacing an `ite` mark by a constant leaves `isForall (.not x)` unchanged. -/
private theorem isForall_not_rt {m bd : SmtTerm} (hm : ∃ c x y, m = .ite c x y)
    (hbd : ∃ s T, bd = .UConst s T) (k : Nat) (x : SmtTerm) :
    isForall (.not (replaceT m bd k x)) = isForall (.not x) := by
  by_cases hex : ∃ y T b, x = .exists y T b
  · obtain ⟨y, T, b, rfl⟩ := hex
    have hno : replaceT m bd k (.exists y T b) = .exists y T b := by
      rcases rep_view (m := m) (bd := bd) k (.exists y T b) with ⟨he, -, -⟩ | ⟨-, e⟩
      · obtain ⟨_, _, _, h⟩ := hm; rw [h] at he; cases he
      · rw [e]; rfl
    rw [hno]
  · have hne : ∀ y T b, x ≠ .exists y T b := fun y T b h => hex ⟨y, T, b, h⟩
    rcases rep_view (m := m) (bd := bd) k x with ⟨_, -, e⟩ | ⟨-, e⟩
    · rw [e]; obtain ⟨s, T, rfl⟩ := hbd
      cases x <;> first | exact (hne _ _ _ rfl).elim | rfl
    · rw [e]
      cases x <;> first | exact (hne _ _ _ rfl).elim | rfl

/-- Arguments built from `Keep.op` / `Keep.not` nodes and `letVarOf` marks: the calls in `Formulas-1` and `BST-1`
whose arguments are `let`-bound calls have this shape before `recLets` replaces the marks by constants. -/
inductive KeptMod (o : Ops) : SmtTerm → Prop
  | mark {m : SmtTerm} {x : native_String} {v : SmtTerm} : letVarOf m = some (x, v) → KeptMod o m
  | op {e : SmtTerm} : o.special e = false → assumeOf e = none → letOf e = none → opCase e = true →
      Plainly o e → (∀ a ∈ argsOf e, KeptMod o a) → KeptMod o e
  | not {x : SmtTerm} : o.special (.not x) = false → isForall (.not x) = false → KeptMod o x → KeptMod o (.not x)

/-- Once all marks are removed, a `KeptMod` term is kept by `rec` whatever the facts. -/
theorem KeptMod.keep_of_unmarked {o : Ops} {t : SmtTerm} (h : KeptMod o t) (hu : Unmarked t) :
    ∀ fs, Keep o fs t := by
  induction h with
  | mark hm =>
    obtain ⟨h0, -⟩ := hu
    exact absurd h0 (markOf_of_letVarOf hm)
  | op hs ha hl hc hp _ ih =>
    intro fs
    obtain ⟨-, hau⟩ := hu
    exact .op hs ha hl hc hp fun a ha' => ih a ha' (hau a ha') fs
  | not hs hf _ ih =>
    intro fs
    obtain ⟨-, hau⟩ := hu
    exact .not hs hf (ih (hau _ (by simp [argsOf])) fs)

/-- A `KeptMod` term stays `KeptMod` when a `letVarOf` mark is replaced by a headless constant. -/
theorem KeptMod.replaceT {o : Ops} (hO : Hyp o) (hR : LetsTame.ReplHyp o)
    (hsp : ∀ s T, o.special (.UConst s T) = false) {m bd : SmtTerm}
    (hm : (letVarOf m).isSome = true) (hbd : ∃ s T, bd = .UConst s T) (hbh : Headless o bd) :
    ∀ (k : Nat) {t : SmtTerm}, KeptMod o t → KeptMod o (Gen.replaceT m bd k t)
  | 0, _, h => h
  | k + 1, t, h => by
    have hmi : ∃ c x y, m = .ite c x y := LetsTame.ite_of_letVarOf hm
    rcases rep_view (m := m) (bd := bd) (k + 1) t with ⟨rfl, -, e⟩ | ⟨-, e⟩
    · rw [e]
      obtain ⟨s, T, rfl⟩ := hbd
      exact .op (hsp s T) rfl rfl rfl
        ⟨by cases hq : o.quotEq (.UConst s T)
            · rfl
            · obtain ⟨_, _, hc⟩ := hO.quotEqEq _ hq; cases hc,
         hO.noQuotArg _, hO.noClass _, hO.noInv _,
         by cases ht : o.truthOf (.UConst s T)
            · rfl
            · obtain ⟨_, _, hc⟩ := hO.truthApp _ (by simp [ht]); cases hc⟩
        (by simp [argsOf])
    · have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hr_eq : withArgsOf t ((argsOf t).map (Gen.replaceT m bd k)) = Gen.replaceT m bd (k + 1) t := by
        rw [e, hsub]
      rw [← hr_eq]
      cases h with
      | mark hv =>
        obtain ⟨v', hv'⟩ := letVarOf_withArgs_rt hmi hv k
        exact .mark hv'
      | @op e₀ hs ha hl hc hp hargs =>
        have hop_eq : opCase (withArgsOf e₀ ((argsOf e₀).map (Gen.replaceT m bd k))) = true := by
          cases e₀ <;> simp_all [opCase, withArgsOf]
        have hass_eq : assumeOf (withArgsOf e₀ ((argsOf e₀).map (Gen.replaceT m bd k))) = none := by
          cases e₀ <;> simp_all [opCase, withArgsOf, assumeOf]
        have hlet_eq : letOf (withArgsOf e₀ ((argsOf e₀).map (Gen.replaceT m bd k))) = none := by
          cases e₀ <;> simp_all [opCase, withArgsOf, letOf]
        have hpl : Plainly o (withArgsOf e₀ ((argsOf e₀).map (Gen.replaceT m bd k))) := by
          rw [hr_eq]
          exact ⟨hR.quotRepl m bd (k + 1) e₀ hm hbd hp.1, hO.noQuotArg _, hO.noClass _, hO.noInv _,
            Option.isNone_iff_eq_none.mp (by
              have := hR.truthRepl m bd (k + 1) e₀ hm hbd hbh (by simp [hp.2.2.2.2])
              simpa [Option.isNone_iff_eq_none] using this)⟩
        refine .op (hr_eq ▸ hR.specialRepl m bd (k + 1) e₀ hm hbd hs) hass_eq hlet_eq hop_eq hpl ?_
        intro a ha'
        rw [argsOf_withArgsOf _ _ (by simp)] at ha'
        obtain ⟨a₀, ha₀, rfl⟩ := List.mem_map.mp ha'
        exact KeptMod.replaceT hO hR hsp hm hbd hbh k (hargs a₀ ha₀)
      | @not x hs hf hx =>
        have hx' := KeptMod.replaceT hO hR hsp hm hbd hbh k hx
        show KeptMod o (.not (Gen.replaceT m bd k x))
        exact .not (hO.specialNot _) (by rw [isForall_not_rt hmi hbd k x]; exact hf) hx'

/-- `KeptMod` is preserved along any sequence of `Repl` steps whose bound constants head no call. -/
theorem Repl.keptMod {o : Ops} (hO : Hyp o) (hR : LetsTame.ReplHyp o)
    (hsp : ∀ s T, o.special (.UConst s T) = false) {x y : SmtTerm} (h : Repl o x y)
    (hbdh : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd → Headless o bd)
    (hx : KeptMod o x) : KeptMod o y := by
  induction h with
  | refl => exact hx
  | step _ hm hre hbd _ ih =>
    have hbc : ∃ s T, _ = .UConst s T := by
      rcases hbd with ⟨rfl, h'⟩ | ⟨n, rfl⟩
      · exact h'
      · exact hO.freshLeaf n "lt" _
    exact ih.replaceT hO hR hsp (by simp [hm]) hbc (hbdh _ _ _ _ _ hm hre hbd) _

/-- A replaced call is `ReplDone` once all its marks are removed and its source arguments are `KeptMod`. -/
theorem replDone_of_keptMod {o : Ops} (hO : Hyp o) (hR : LetsTame.ReplHyp o)
    (hsp : ∀ s T, o.special (.UConst s T) = false)
    (hbdh : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd → Headless o bd)
    {s s' : SmtTerm} (hr : Repl o s s') (hu : Unmarked s') (hk : ∀ a ∈ argsOf s, KeptMod o a) :
    ReplDone o s' := by
  refine ⟨hu, fun a' ha' fs => ?_⟩
  have hargs : ∀ {x y : SmtTerm}, Repl o x y → (∀ a ∈ argsOf x, KeptMod o a) →
      (∃ s₀ T₀, y = .UConst s₀ T₀) ∨ ∀ a' ∈ argsOf y, KeptMod o a' := by
    intro x y hxy hx
    induction hxy with
    | refl => exact .inr hx
    | @step x y m v re bd nm k _ hm hre hbd _ ih =>
      have hbc : ∃ s₀ T₀, bd = .UConst s₀ T₀ := by
        rcases hbd with ⟨rfl, h'⟩ | ⟨n, rfl⟩
        · exact h'
        · exact hO.freshLeaf n "lt" _
      rcases rep_view (m := m) (bd := bd) k y with ⟨_, -, e⟩ | ⟨-, e⟩
      · rw [e]; exact .inl hbc
      · rcases ih with hU | hya
        · obtain ⟨s₀, T₀, rfl⟩ := hU
          rw [e]; exact .inr (by simp [argsOf])
        · rw [e]
          refine .inr fun z hz => ?_
          rw [argsOf_withArgsOf _ _ (by simp)] at hz
          obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz
          exact (hya z₀ hz₀).replaceT hO hR hsp (by simp [hm]) hbc (hbdh _ _ _ _ _ hm hre hbd) _
  rcases hargs hr hk with hU | ha'k
  · obtain ⟨s₀, T₀, rfl⟩ := hU
    simp [argsOf] at ha'
  · obtain ⟨-, hau⟩ := hu
    exact (ha'k a' ha').keep_of_unmarked (hau a' ha') fs

/-- **`SiteAReplaced` from the generator invariant that every `SiteA` witness has its marks replaced (`Unmarked`)
and its source arguments `KeptMod`** (as for calls whose arguments are `let`-bound calls in `Formulas-1` and
`BST-1`). -/
theorem siteAReplaced_of_keptMod {o : Ops} (hO : Hyp o) (hR : LetsTame.ReplHyp o)
    (hsp : ∀ s T, o.special (.UConst s T) = false)
    (hbdh : ∀ m nm v re bd, letVarOf m = some (nm, v) → Out o v re → LetBd o re bd → Headless o bd)
    {start e₀ : SmtTerm} {P : List PathRow}
    (h : ∀ g fi, SiteA o start e₀ P g fi →
      ∃ L L' s s' k, PathLits o start P g L' ∧ ReplL o L L' ∧ WithinA L k true e₀ s ∧ Repl o s s' ∧
        o.call s = true ∧ o.call s' = true ∧ Unmarked s' ∧ (∀ a ∈ argsOf s, KeptMod o a) ∧
        ∃ as, List.Forall₂ (Out o) (argsOf s') as ∧ fi = withArgsOf s' as) :
    SiteAReplaced o start e₀ P := by
  intro g fi hs
  obtain ⟨L, L', s, s', k, hL, hr, hw, hrs, hc, hc', hu, hkm, has⟩ := h g fi hs
  exact ⟨L, L', s, s', k, hL, hr, hw, hrs, hc, hc', replDone_of_keptMod hO hR hsp hbdh hrs hu hkm, has⟩

end Sites

end Inox.Rules.Coverage.Gen
