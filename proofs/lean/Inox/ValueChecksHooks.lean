import Inox.ValueChecksEnc
import Inox.TypesFitCheck
import Inox.DeclaredTypes

/-!
# The encodings of values are checked in the encoded program

The hooks of `value_rel` (`QHooks`) for the predicate `QE`: the encoding of a value is checked by
`value_checks` in the encoded program, at the encoded type, under instances that `instances-ok`
accepts, unless it has a gap (`Gap`). The gaps are the closures with type bindings, which the
closures of generic functions have and `enc_typed_insts` doesn't cover yet, and the sets and maps
whose elements or keys are of kinds with functions or propositions, whose distinctness
`distinct_alike` doesn't carry over. The instances of the parts are combined into one list
(`combine_gen`).
-/

namespace Inox.Encoded

open Inox.Semantics Inox.Bags Inox.Joined

/-! ## Combining instances -/

section Combine
variable {P : Program}

/-- Properties of lists of instances that agreeing instances keep, each given by instances that
`instances-ok` accepts, hold together under one such list. -/
theorem combine_gen {α : Type} (C : α → List Instance → Prop)
    (hm : ∀ a g g', InstAgree (instL g) (instL g') → C a g → C a g') :
    ∀ l : List α, (∀ a ∈ l, ∃ g, instances_ok P g g = true ∧ FunsOk P g ∧ C a g) →
      ∃ g, instances_ok P g g = true ∧ FunsOk P g ∧ ∀ a ∈ l, C a g
  | [], _ => ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h, fun _ h => by simp at h⟩
  | a :: l, h => by
    obtain ⟨g1, h1, f1, c1⟩ := h a List.mem_cons_self
    obtain ⟨g2, h2, f2, c2⟩ := combine_gen C hm l fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨g1 ++ g2, instances_ok_append h1 h2 f1, funsOk_append f1 f2, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · exact hm _ _ _ (by rw [instL_append]; exact instAgree_append _ _) c1
    · exact hm _ _ _ (instAgree_shadow h1 h2 f1) (c2 b hb)

end Combine

/-! ## Gaps -/

/-- The kinds of the input types that a type `t'` of the encoded program encodes have neither
functions nor propositions. -/
def FoEnc (N : Bags.Names) (S : Sig) (K : EncCfg) (t' : Ty) : Prop :=
  ∀ u, erase t' = encTy N (erase u) → Fo S (kindOf K u)

/-- A value of the encoded program with a closure with type bindings, or a set or a map whose
elements or keys may be of kinds with functions or propositions. -/
inductive Gap (ss0 : List ADTSort) (N : Bags.Names) (S : Sig) (K : EncCfg) : Value → Prop where
  | clo {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding} (h : tys ≠ []) :
      Gap ss0 N S K (.ClosureV ps b (.Env tys vars))
  | undecl {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding}
      (h : declared_params ss0 (decParams N ps) = false) : Gap ss0 N S K (.ClosureV ps b (.Env tys vars))
  | cap {ps : List Param} {b : Expr} {tys : List TypeBinding} {vars : List Binding} {x : Id} {v : Value}
      (hm : Binding.Binding x v ∈ vars) (h : Gap ss0 N S K v) : Gap ss0 N S K (.ClosureV ps b (.Env tys vars))
  | tuple {xs : List Value} {v : Value} (hm : v ∈ xs) (h : Gap ss0 N S K v) : Gap ss0 N S K (.TupleV xs)
  | adt {c : Id} {tps : List Ty} {xs : List Value} {v : Value} (hm : v ∈ xs) (h : Gap ss0 N S K v) :
      Gap ss0 N S K (.ADTV c tps xs)
  | set {t : Ty} {xs : List Value} (h : ¬ FoEnc N S K t) : Gap ss0 N S K (.SetV t xs)
  | setE {t : Ty} {xs : List Value} {v : Value} (hm : v ∈ xs) (h : Gap ss0 N S K v) :
      Gap ss0 N S K (.SetV t xs)
  | map {kt vt : Ty} {xs : List MapEntry} {d : Value} (h : ¬ FoEnc N S K kt) :
      Gap ss0 N S K (.MapV kt vt xs d)
  | mapK {kt vt : Ty} {xs : List MapEntry} {d a b : Value} (hm : MapEntry.MapEntry a b ∈ xs)
      (h : Gap ss0 N S K a) : Gap ss0 N S K (.MapV kt vt xs d)
  | mapV {kt vt : Ty} {xs : List MapEntry} {d a b : Value} (hm : MapEntry.MapEntry a b ∈ xs)
      (h : Gap ss0 N S K b) : Gap ss0 N S K (.MapV kt vt xs d)
  | mapD {kt vt : Ty} {xs : List MapEntry} {d : Value} (h : Gap ss0 N S K d) : Gap ss0 N S K (.MapV kt vt xs d)

/-- The encoding `v'` of a value of the type `t`, without gaps, is checked in the encoded program
`P` at the encoded type, with the lambdas `L'`, under instances that `instances-ok` accepts. -/
def QE (O : Oracle) (P : Program) (L' : List LambdaEntry) (ss0 : List ADTSort) (N : Bags.Names) (S : Sig) (K : EncCfg)
    (t : Ty) (v' : Value) : Prop :=
  ¬ Gap ss0 N S K v' → ∃ g, instances_ok P g g = true ∧ FunsOk P g ∧
    value_checks O P g L' (encTy N (erase t)) v' = true

/-- What the encodings of the closures of the lambdas of the input that `L` lists give: `QE` of the
closure, from `QE` of the captured values of its context. -/
def QLE (O : Oracle) (P : Program) (L' : List LambdaEntry) (ss0 : List ADTSort) (N : Bags.Names) (S : Sig) (K : EncCfg)
    (ps : List Param) (b : Expr) (ctx : List Param) (tys : List TypeBinding) (ps' : List Param)
    (b' : Expr) (tys' : List TypeBinding) : Prop :=
  ∀ ts u vars vars',
    (∀ x v t, occurs_free x (.Lambda ps b) = true → lookup_var vars x = .Ok v →
      ctx_type (entryCtx O tys ctx) x = some t →
      ∃ v', lookup_var vars' x = .Ok v' ∧ QE O P L' ss0 N S K (erase t) v') →
    QE O P L' ss0 N S K (.FunctionType ts u) (.ClosureV ps' b' (.Env tys' vars'))

/-! ## Lemmas -/

theorem lookup_var_mem {x : Id} {v : Value} : ∀ {vars : List Binding},
    lookup_var vars x = .Ok v → Binding.Binding x v ∈ vars
  | [], h => by simp [lookup_var] at h
  | .Binding y w :: rest, h => by
    simp only [lookup_var] at h
    split at h
    · rename_i hxy; cases h; subst hxy; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_var_mem h)

theorem mem_ids_of_ctx_type {x : Id} : ∀ {c : List Param} {t : Ty},
    ctx_type c x = some t → x ∈ param_ids c
  | [], _, h => by simp [ctx_type] at h
  | .Param y u :: c, t, h => by
    simp only [ctx_type] at h
    split at h
    · rename_i hxy; subst hxy; simp [param_ids]
    · simp only [param_ids, List.mem_cons]; exact .inr (mem_ids_of_ctx_type h)

theorem gapFree_body {N : Bags.Names} {K : EncCfg} {ps : List Param} {b : Expr}
    (h : gapFree N K (.Lambda ps b) = true) : gapFree N K b = true := by
  simp only [gapFree, anyE, Bool.not_eq_true', Bool.or_eq_false_iff] at h ⊢
  exact h.2.2

theorem noBagPs_of_gapFree {N : Bags.Names} {K : EncCfg} {ps : List Param} {b : Expr}
    (h : gapFree N K (.Lambda ps b) = true) : noBagPs N ps = true := by
  simp only [gapFree, anyE, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  exact noBagPs_of_any h.2.1

theorem encTBs_ne_nil {N : Bags.Names} {tys : List TypeBinding} (h : tys ≠ []) : encTBs N tys ≠ [] := by
  cases tys with
  | nil => exact absurd rfl h
  | cons b _ => cases b; simp [encTBs]

/-- The field types of a constructor, at the erased type arguments, up to erasure. -/
theorem field_types_erase {cs : List Constructor} {ss : List ADTSort} {s c : Id} {tps fts : List Ty}
    (h : field_types cs ss s tps c = some fts) :
    ∃ fts0, field_types cs ss s (erase_all tps) c = some fts0 ∧ erase_all fts0 = erase_all fts := by
  unfold field_types at h ⊢
  split at h
  · split at h
    · split at h
      · cases h
        rename_i fields _ _ tparams _ _ _ hs
        simp only [hs, dite_true]
        exact ⟨_, rfl, erase_all_subst_types_zip tparams (by rw [erase_all_erase_all]) _⟩
      · cases h
    · cases h
  · cases h

theorem gap_encodeEntries {ss0 : List ADTSort} {N : Bags.Names} {S : Sig} {K : EncCfg} {A : Ty} {y : Value} {n : Int} :
    ∀ {ys : List BagEntry}, BagEntry.BagEntry y n ∈ ys → Gap ss0 N S K y →
      Gap ss0 N S K (encodeEntries N A ys)
  | [], hm, _ => by cases hm
  | .BagEntry z m :: ys, hm, hg => by
    simp only [encodeEntries]
    rcases List.mem_cons.1 hm with e | hm
    · cases e
      exact .adt (List.mem_cons_of_mem _ List.mem_cons_self) (.adt List.mem_cons_self hg)
    · exact .adt (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (gap_encodeEntries hm hg)

theorem entriesRel_mono {Q1 Q2 : Value → Prop} : ∀ {xs ys : List BagEntry},
    EntriesRel (fun _ y => Q1 y) xs ys → (∀ y n, BagEntry.BagEntry y n ∈ ys → Q1 y → Q2 y) →
    EntriesRel (fun _ y => Q2 y) xs ys
  | _, _, .nil, _ => .nil
  | _, _, .cons m hq hr, h =>
    .cons m (h _ m List.mem_cons_self hq)
      (entriesRel_mono hr fun y n hm hy => h y n (List.mem_cons_of_mem _ hm) hy)

section Shapes
variable {O : Oracle} {P : Program} {N : Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig} {K : EncCfg}

theorem rel_adt_tps {s c : Id} {tps vtps tps' : List Ty} {xs xs' : List Value}
    (hr : Rel O P N R E T0 Ko S (kindOf K (.ADTType s tps)) (.ADTV c vtps xs) (.ADTV c tps' xs')) :
    tps' = encTys N vtps ∧ xs.length = xs'.length := by
  simp only [kindOf] at hr
  split at hr
  · cases hr with
    | app _ hr htps _ =>
      have := rel_tuple_length hr
      exact ⟨htps, by rw [this.1, this.2]⟩
  · cases hr with
    | adt _ hr htps =>
      have := rel_tuple_length hr
      refine ⟨?_, by rw [this.1, this.2]⟩
      rcases htps with ⟨rfl, h⟩ | ⟨rfl, -⟩
      · exact h.symm
      · rfl

/-- The encoding of a value of a datatype whose encoded fields are checked. -/
theorem adt_check {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort}
    {is' : List Interpretation} {eqv : FunctionEquality} {ft : FunctionTypes}
    {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
    {eqv2 : FunctionEquality} {ft2 : FunctionTypes}
    (hfields : ∀ c s tps fts, ctor_sort cs c = some s → field_types cs ss s tps c = some fts →
      field_types cs' ss' s (encTys N tps) c = some (encTys N fts))
    {gt0 : List Instance} {L0 : List LambdaEntry} {g : List Instance} {L' : List LambdaEntry}
    {s c : Id} {tps vtps fts tps' : List Ty} {xs xs' : List Value}
    (hf : field_types cs ss s tps c = some fts)
    (hc : value_checks O (.Program fs cs ss is' eqv ft) gt0 L0 (.ADTType s tps) (.ADTV c vtps xs) = true)
    (hr : Rel O P N R E T0 Ko S (kindOf K (.ADTType s tps)) (.ADTV c vtps xs) (.ADTV c tps' xs'))
    (hq : equality_ok ss gt0 s tps fts = true → ∀ fts', erase_all fts' = encTys N (erase_all fts) →
      equality_ok ss' g s (encTys N (erase_all tps)) fts' = true)
    (h : ∀ p ∈ (erase_all fts).zip xs',
      value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase p.1)) p.2 = true) :
    value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase (.ADTType s tps)))
      (.ADTV c tps' xs') = true := by
  have hc' := hc
  rw [value_checks] at hc'
  simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨rfl, hqk⟩, hvs⟩ := hc'
  obtain ⟨htps, hlen⟩ := rel_adt_tps hr
  subst htps
  obtain ⟨fts0, hf0, he0⟩ := field_types_erase hf
  have hf' := hfields c s _ _ (ctor_sort_of_field_types hf) hf0
  simp only [erase, encTy]
  rw [value_checks]
  simp only [hf', Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by rw [erase_all_enc, erase_all_erase_all],
    hq hqk _ (by rw [erase_all_enc, he0])⟩, ?_⟩
  rw [erase_all_enc, he0]
  have := values_check_enc (O := O) (N := N) (P' := .Program fs' cs' ss' is2 eqv2 ft2) (gt' := g)
    (L' := L') (ts := erase_all fts) (xs' := xs')
    (by rw [values_check_length hvs, hlen]) h
  rwa [erase_all_erase_all] at this

end Shapes

/-! ## The hooks -/

section Hooks
variable {O : Oracle} {N : Bags.Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {Ko : Value → Prop} {S : Sig} {K : EncCfg}
  {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is' : List Interpretation}
  {eqv : FunctionEquality} {ft : FunctionTypes}
  {fs' : List FunDef} {cs' : List Constructor} {ss' : List ADTSort} {is2 : List Interpretation}
  {eqv2 : FunctionEquality} {ft2 : FunctionTypes} {gt : List Instance} {L L' : List LambdaEntry}
  {inv bi eq b1 b2 : Id}

/-- The hooks of `value_rel` for `QE`, for an input whose functions have no type parameters
(`ProgFit`) and whose instances `instances-ok` accepts. -/
theorem qHooks
    (hB : BaseCore O (.Program fs cs ss is' eqv ft) (.Program fs' cs' ss' is2 eqv2 ft2) N R E T0 Ko S
      inv bi eq b1 b2)
    (hF : ProgFit N inv bi eq fs cs ss fs' cs' ss' is2 eqv2 ft2)
    (hgt : instances_ok (.Program fs cs ss is' eqv ft) gt gt = true)
    (hO : O.SoundRest)
    (hKt : ∀ a, K.tparam a = .int)
    (hKe : ∀ t, erase t = t → erase (K.elemTy t) = t)
    (hKr : ∀ base, Refines (K.elemTy base) base)
    (hKf : ∀ x e, K.fresh e = x → occurs_free x e = false) (hKm : K.merge = none)
    (hKv : ∀ x t, occurs_free_type x (K.elemTy t) = false)
    (hKd : ∀ t, declared_type ss t = true → declared_type ss (K.elemTy t) = true)
    (hSs : ∀ s, (∃ d, lookup_sort ss s = .Ok d) → ∃ d, lookup_sort ss' s = .Ok d)
    (hWs : ∃ d, lookup_sort ss' N.wbag = .Ok d)
    (hcsd : ∀ c s fl, Constructor.Constructor c s fl ∈ cs → declared_params ss fl = true)
    (hgtd : ∀ g us ts u, Instance.Instance g us ts u ∈ gt → declared_type ss u = true) :
    QHooks O (.Program fs' cs' ss' is2 eqv2 ft2) N R E T0 Ko S K fs cs ss is' eqv ft gt L
      (QE O (.Program fs' cs' ss' is2 eqv2 ft2) L' ss N S K)
      (QLE O (.Program fs' cs' ss' is2 eqv2 ft2) L' ss N S K) where
  base := fun t v v' hb hc hr _ =>
    ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h, base_check hKt hb hc hr _ _ _⟩
  tuple := by
    intro ts xs xs' hc hr hq hng
    obtain ⟨g, hok, hfo, hall⟩ := combine_gen
      (fun (p : Ty × Value) g => value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L'
        (encTy N (erase p.1)) p.2 = true)
      (fun p g g' hA h => value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h) (ts.zip xs')
      (fun p hp => hq p hp fun hg => hng (.tuple (List.of_mem_zip hp).2 hg))
    exact ⟨g, hok, hfo, tuple_check hc hr hall⟩
  adt := by
    intro s tps c vtps xs fts tps' xs' hf hc hr hq hng
    obtain ⟨g, hok, hfo, hall⟩ := combine_gen
      (fun (p : Ty × Value) g => value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L'
        (encTy N (erase p.1)) p.2 = true)
      (fun p g g' hA h => value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h) ((erase_all fts).zip xs')
      (fun p hp => hq p hp fun hg => hng (.adt (List.of_mem_zip hp).2 hg))
    obtain ⟨gE, hokE, hfoE, hcall, -⟩ := value_insts (L := []) hF hgt (by simp)
    have hA : InstAgree (instL g) (instL (gE ++ g)) := instAgree_shadow hokE hok hfoE
    refine ⟨gE ++ g, instances_ok_append hokE hok hfoE, funsOk_append hfoE hfo,
      adt_check (fun _ _ _ _ _ h => hF.fieldsEnc h) hf hc hr
        (fun hqk _ hfe => equality_ok_append _
          (equality_ok_enc hF hgt hokE hcall hfe (equality_ok_erase hqk)))
        fun p hp => value_checks_mono hA _ _ (Nat.lt_succ_self _) _ (hall p hp)⟩
  set := by
    intro u t xs t' xs' hc hr hq hng
    have hk : Fo S (kindOf K u) := by
      have hr' := hr
      simp only [kindOf] at hr'
      obtain ⟨_, _, _, _, he, he', -, ht⟩ := rel_set_inv hr'
      cases he; cases he'
      have hu : erase t = erase u := by
        rw [value_checks] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.1
      by_contra hk
      exact hng (.set fun hfo => hk (hfo u (by rw [tyEnc_check ht hu, erase_encTy_erase])))
    obtain ⟨g, hok, hfo, hall⟩ := combine_gen
      (fun (x : Value) g => value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L'
        (encTy N (erase u)) x = true)
      (fun x g g' hA h => value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h) xs'
      (fun x hx => hq x hx fun hg => hng (.setE hx hg))
    exact ⟨g, hok, hfo, set_check hB hk hc hr hall⟩
  bag := by
    intro u t xs ys hc hys hr hng
    obtain ⟨g, hok, hfo, hall⟩ := combine_gen
      (fun (e : BagEntry) g => match e with
        | .BagEntry y _ => value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L'
          (encTy N (erase u)) y = true)
      (fun e g g' hA h => by
        obtain ⟨y, n⟩ := e
        exact value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h) ys
      (fun e he => by
        obtain ⟨y, n⟩ := e
        exact entriesRel_right hys y n he fun hg =>
          hng (.adt List.mem_cons_self (gap_encodeEntries he hg)))
    obtain ⟨gE, hokE, hfoE, -, -, -, heq⟩ := value_insts (L := [encTy N (erase u)]) hF hgt
      (by simp [erase_encTy_erase])
    have hA : InstAgree (instL g) (instL (gE ++ g)) := instAgree_shadow hokE hok hfoE
    refine ⟨gE ++ g, instances_ok_append hokE hok hfoE, funsOk_append hfoE hfo,
      bag_check hF.bags hF.bagSort hF.wrap (hB.erased _)
        (equality_ok_append _ (wrap_equality_ok hF (erase_encTy_erase u) (heq _ (by simp)))) hc
        (entriesRel_mono hys fun y n hm _ =>
          value_checks_mono hA _ _ (Nat.lt_succ_self _) _ (hall (.BagEntry y n) hm)) hr⟩
  map := by
    intro k w kt vt xs d kt' vt' xs' d' hc hr hq hd hng
    have hk : Fo S (kindOf K k) := by
      have hr' := hr
      simp only [kindOf] at hr'
      obtain ⟨_, _, _, _, _, _, _, _, he, he', -, -, hkt, -⟩ := rel_map_inv hr'
      cases he; cases he'
      have hu : erase kt = erase k := by
        rw [value_checks] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact hc.1.1.1
      by_contra hk
      exact hng (.map fun hfo => hk (hfo k (by rw [tyEnc_check hkt hu, erase_encTy_erase])))
    obtain ⟨g, hok, hfo, hall⟩ := combine_gen
      (fun (e : MapEntry) g => match e with
        | .MapEntry a b => value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase k)) a = true ∧
          value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase w)) b = true)
      (fun e g g' hA h => by
        obtain ⟨a, b⟩ := e
        exact ⟨value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h.1,
          value_checks_mono hA _ _ (Nat.lt_succ_self _) _ h.2⟩) xs'
      (fun e he => by
        obtain ⟨a, b⟩ := e
        obtain ⟨ga, hoka, hfoa, hca⟩ := (hq a b he).1 fun hg => hng (.mapK he hg)
        obtain ⟨gb, hokb, hfob, hcb⟩ := (hq a b he).2 fun hg => hng (.mapV he hg)
        exact ⟨ga ++ gb, instances_ok_append hoka hokb hfoa, funsOk_append hfoa hfob,
          value_checks_mono (by rw [instL_append]; exact instAgree_append _ _) _ _ (Nat.lt_succ_self _) _ hca,
          value_checks_mono (instAgree_shadow hoka hokb hfoa) _ _ (Nat.lt_succ_self _) _ hcb⟩)
    obtain ⟨gd, hokd, hfod, hcd⟩ := hd fun hg => hng (.mapD hg)
    refine ⟨g ++ gd, instances_ok_append hok hokd hfo, funsOk_append hfo hfod, ?_⟩
    have hA1 : InstAgree (instL g) (instL (g ++ gd)) := by rw [instL_append]; exact instAgree_append _ _
    refine map_check hB hk hc hr (fun a' b' hm => ?_)
      (value_checks_mono (instAgree_shadow hok hokd hfo) _ _ (Nat.lt_succ_self _) _ hcd)
    have := hall _ hm
    exact ⟨value_checks_mono hA1 _ _ (Nat.lt_succ_self _) _ this.1,
      value_checks_mono hA1 _ _ (Nat.lt_succ_self _) _ this.2⟩
  refine := fun x u p v' h hng => by simpa [erase] using h hng
  closure := by
    intro ts u ps b tys vars c ps' b' tys' vars' hc hcb hcap hty hr hQv hbr hng
    rcases hbr with ⟨hp, -, hdc, hgf, -, rfl, rfl, rfl⟩ | ⟨-, ctx, -, rfl, hql⟩
    · cases tys with
      | cons tb tys => exact absurd (Gap.clo (encTBs_ne_nil (List.cons_ne_nil tb tys))) hng
      | nil =>
      -- the captured values of the context
      obtain ⟨gc, hokc, hfoc, hallc⟩ := combine_gen (P := .Program fs' cs' ss' is2 eqv2 ft2)
        (fun x g => ∀ v t, occurs_free x (.Lambda ps b) = true → lookup_var vars x = .Ok v →
          ctx_type c x = some t → ∃ v', lookup_var vars' x = .Ok v' ∧
            value_checks O (.Program fs' cs' ss' is2 eqv2 ft2) g L' (encTy N (erase t)) v' = true)
        (fun x g g' hA h v t h1 h2 h3 => by
          obtain ⟨v', hv', hc'⟩ := h v t h1 h2 h3
          exact ⟨v', hv', value_checks_mono hA _ _ (Nat.lt_succ_self _) _ hc'⟩)
        (param_ids c) (fun x _ => by
          by_cases hx : ∃ v t, occurs_free x (.Lambda ps b) = true ∧ lookup_var vars x = .Ok v ∧
              ctx_type c x = some t
          · obtain ⟨v, t, h1, h2, h3⟩ := hx
            obtain ⟨v', hv', hq⟩ := hQv x v t h2 h3
            obtain ⟨g, hok, hfo, hcg⟩ := hq fun hg => hng (.cap (lookup_var_mem hv') hg)
            refine ⟨g, hok, hfo, fun v1 t1 _ h2' h3' => ?_⟩
            rw [h2] at h2'; cases h2'
            rw [h3] at h3'; cases h3'
            exact ⟨v', hv', by rw [erase_erase] at hcg; exact hcg⟩
          · exact ⟨[], by simp [instances_ok], fun _ _ _ _ h => by simp at h,
              fun v t h1 h2 h3 => absurd ⟨v, t, h1, h2, h3⟩ hx⟩)
      -- the body
      have hT : type_of (.Program fs cs ss is' eqv ft) gt [] (bodyCtx [] c ps) b = some (erase u) := by
        simp only [is_type] at hty
        split at hty
        · rename_i T hT; simp only [decide_eq_true_eq] at hty; subst hty; exact hT
        · cases hty
      obtain ⟨gb, hokb, hfob, htb⟩ := enc_typed_insts (K := K) hF hgt hKe hKr hKf hKm hT (gapFree_body hgf)
      have hpts : erase_all (param_types ps) = erase_all ts := by
        rw [value_checks] at hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [env_subst] at hc
        rw [← erase_substs_nil]; exact hc.1
      refine ⟨gb ++ gc, instances_ok_append hokb hokc hfob, funsOk_append hfob hfoc, ?_⟩
      have hps : declared_params ss ps = true := by
        cases hd : declared_params ss ps
        · refine absurd (Gap.undecl ?_) hng
          rw [decPs_encPs N ps (noBagPs_of_gapFree hgf)]; exact hd
        · rfl
      refine closure_enc_check (Pi := .Program fs cs ss is' eqv ft) (P' := .Program fs' cs' ss' is2 eqv2 ft2)
        hO hKv (declared_encTy hSs hWs) hKd
        (fun ctx e T hc he hT => type_of_declared' hcsd hgtd (fun x u h => by simp [ctx_type] at h) hc he hT)
        hpts hp hps hdc hcb (fun x v t h1 h2 h3 => ?_)
        (type_of_mono (by rw [instL_append]; exact instAgree_append _ _) htb)
      obtain ⟨v', hv', hcv⟩ := hallc x (mem_ids_of_ctx_type h3) v t h1 h2 h3
      exact ⟨v', hv', value_checks_mono (instAgree_shadow hokb hokc hfob) _ _ (Nat.lt_succ_self _) _ hcv⟩
    · exact hql ts u vars vars' (fun x v t _ h2 h3 => hQv x v t h2 h3) hng

end Hooks

end Inox.Encoded
