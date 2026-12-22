/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.Applications
import Inox.Joined.LamSim
import Inox.Bridge.Complete
import Inox.Rules.LamMeaning

/-!
# What the graph of the applications answers is what the bodies of the lambdas give

The graph of the functions that applications of function values call (`appGraph`) answers a code by
the applications, in the semantics, of the function values of its class. Here is the converse of
`app_link`: where it answers the code of a function value `v`, that function value has a value of
the arguments in the evaluator of the proofs, which the answer is the lowering of
(`fapply_of_appFun`). So the applications of the code of a lambda run its body.

The classes of the codes are those of function values with the same results (`CSame`), so this
needs nothing of the coding beyond them: neither that codes tell lambdas apart nor that a code has
one function value.

The semantics may give a value where the evaluator of the proofs gives none, at an assumption of a
proposition that the evaluator doesn't decide. It doesn't where what the oracle says of
propositions, the evaluator says (`Decides`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge Inox.FMono Inox.AnswerMono
open Inox.Simplified (OfTy)
open Inox.Encoded (IsPrim)

set_option linter.unusedSectionVars false

section Codes
variable [FunTyping]

/-- What the oracle answers `true` about `P`, the evaluator of the proofs decides. An oracle that
says `true` only where the semantics determines it (`Oracle.TypingWF`) is one where the evaluator
is complete for `P` (`Inox.Complete.good_of_detC`). -/
def Decides (O : Oracle) (P : Program) : Prop :=
  ∀ q, ¬ q.IsExt → Inox.Complete.OnP P q → O.answer q = true → Inox.Complete.Good O q

theorem decides_total {O : Oracle} {PW : Program} (hO : O.Sound) (hR : O.Respects)
    (hT : O.TypingWF PW) {c d f g h} : Decides O (.Program c d f g h .TotalFunctions) :=
  fun q hq hon ha => Inox.Complete.good_of_detC hO hR hT (hT.true_detC q hq ha) hon

/-- An application of a function value with a value in the semantics has it in the evaluator of the
proofs. -/
theorem fapply_of_apply {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P) {n : Int}
    {f : Value} {vs : List Value} {v : Value} (h : apply O P true n f vs = .Ok v) :
    fapply noGraph O P n f vs = .Ok v := by
  have h1 : fapply noGraph O P n f vs =
      apply_with O (qaOf (asmC noGraph O P)) P true n f vs :=
    feq_apply (fun _ env e => feval_eq_asmC O P (n - 1) env e) f vs
  rw [h1]
  exact (le_apply_of (Int.le_refl n) (fun _ e env =>
    Inox.AnswerMono.eval_mono hO (Inox.Complete.ansLe_good hD) (Int.le_refl _) e env) f vs).ok
    (by rw [apply_with_answer']; exact h)

/-- An expression with a value in the semantics has it in the evaluator of the proofs. -/
theorem feval_of_eval {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P) {n : Int}
    {env : Env} {e : Expr} {v : Value} (h : eval O P true n env e = .Ok v) :
    feval noGraph O P n env e = .Ok v := by
  rw [feval_eq_asmC]
  exact (Inox.AnswerMono.eval_mono hO (Inox.Complete.ansLe_good hD) (Int.le_refl _) e env).ok
    (by rw [eval_with_answer]; exact h)

/-- The applications of the function value of a lambda with lets around it are those of the lambda
whose body has the lets. -/
theorem letsFn_apply {O : Oracle} {P : Program} (hO : O.Sound) (hD : Decides O P)
    {ds : List (Id × Expr)} {ps : List Param} {b : Expr} {vs : List Binding}
    (hds : letsIn ps ds = true) {n : Int} {as : List Value} {r : Value}
    (h : fapply noGraph O P n (letsFn O P ds ps b vs) as = .Ok r) :
    ∃ m, fapply noGraph O P m (.ClosureV ps (letsE ds b) (.Env [] vs)) as = .Ok r := by
  by_cases hx : ∃ v n, eval O P true n (.Env [] vs) (letsE ds (.Lambda ps b)) = .Ok v
  · obtain ⟨v, m, hv⟩ := hx
    rw [letsFn_eq hO hv] at h
    exact lets_apply hO hds (feval_of_eval hO hD hv) h
  · rw [letsFn_none hx, Inox.FLocal.fapply_capture Inox.FLocal.asmC_local] at h
    exact ⟨n, h⟩

variable {cd : Ty → Value → Int}

/-- Values related to themselves are each of its own class. -/
theorem relTs_self {O : Oracle} {P : Program} : ∀ {xs : List Value} {Ts : List Ty},
    List.Forall₂ (fun x T => TR O P (erase T) x x) xs Ts →
      RelTs (CSame O P) (erase_all Ts) xs xs
  | _, _, .nil => trivial
  | _, _, .cons h hs => by
    simp only [erase_all, RelTs]
    exact ⟨.step (cstep_self h), relTs_self hs⟩

/-- With codes of classes, a value of the code of a function value `w` made at a type of the
erasure of `T`, where `w` is related to itself, is of the class of `w` there. -/
theorem csame_of_codesT {O : Oracle} {P : Program} (hC : ClassCodes O P cd) {j : Int}
    {B : Value → Prop} {w w0 : Value} (hw : codesT cd j = some B) {T : Ty}
    (hjT : ∃ T0, erase T0 = erase T ∧ cd T0 w = j) (hwS : TR O P (erase T) w w) (hb0 : B w0) :
    CSame O P (erase T) w0 w := by
  obtain ⟨T1, h1⟩ := codes_some hw hb0
  obtain ⟨T0, hT0, h0⟩ := hjT
  obtain ⟨he, hc⟩ := hC (h1.trans h0.symm)
  rcases hc with rfl | h
  · exact .step (cstep_self hwS)
  · rwa [he, hT0] at h

/-- **What `appFun` answers a code is the value of the function value.** Where `v` is a function
value of the type `Ts → U` whose code `j` is made at a type of its erasure, and `appFun` answers
`j` and the arguments `ws`, then `v` has a value at arguments related to values of the normal forms
of `ws`, of the class of its result type. -/
theorem fapply_of_appFun {O : Oracle} (hO : O.Sound) {R : InputRead} (hD : Decides O R.program) (hTW : O.TypingWF R.program)
    {K : Id → Option Id} (hC : ClassCodes O R.program cd)
    {τ τs : List (Id × Id)} {μ : List (Ty × Id)} {ds : Id → Bool} {fg cg : List (Ty × Id)} {Ts : List Ty} {U : Ty}
    {H : Ty → Bool} {W : List Value → List Value → Prop} {j : Int} {v : Value}
    (hjT : ∃ T0, erase T0 = erase (.FunctionType Ts U) ∧ cd T0 v = j)
    (hvS : TR O R.program (erase (.FunctionType Ts U)) v v) {ws : List Value} {a : Value}
    (h : appFun cd O R K (codesT cd) τ τs μ ds fg cg H W Ts U (.IntV j :: ws) = .Ok a) :
    ∃ xs n r, W xs ws ∧
      fapply noGraph O R.program n v xs = .Ok r ∧ TR O R.program (erase U) r r := by
  obtain ⟨B, w, r0, xs, hj, hbw, -, -, ⟨n, hn⟩, -, rfl, hS, hW⟩ := appFun_okA h
  have hwv := csame_of_codesT hC hj hjT hvS hbw
  simp only [erase] at hwv
  have hargs : RelTs (CSame O R.program) (erase_all Ts) xs xs := relTs_self hS
  obtain ⟨m, r, hr, hrr⟩ := csame_apply hO hTW hwv hargs hn
  exact ⟨xs, m, r, hW, fapply_of_apply hO hD hr, (csame_self hrr).2⟩

/-! ## Values that a value is lowered to -/

mutual
/-- A value without function values is lowered to one value of Logos. -/
theorem vr_det {K : Id → Option Id} {C : Codes} (D : List Data) : ∀ {v a b : Value},
    has_closure v = false → VR K C v a → VR K C v b → trV D a = trV D b
  | _, _, _, _, .prim h, h2 => by rw [vr_prim h2 h]
  | _, _, _, hc, .adt h hs, h2 => by
    cases h2 with
    | prim h => simp [IsPrim] at h
    | adt h' hs' =>
      rw [h] at h'
      cases h'
      simp only [trV]
      have := vrs_det D (by simpa only [has_closure] using hc) hs hs'
      split
      · rw [trVs_eq, trVs_eq, this]
      · rfl
  | _, _, _, hc, .tuple hs, h2 => by
    cases h2 with
    | prim h => simp [IsPrim] at h
    | tuple hs' =>
      have := vrs_det D (by simpa only [has_closure] using hc) hs hs'
      simp only [trV, trVl_eq, this]
      split
      · rw [trVs_eq, trVs_eq, this]
      · rfl
  | _, _, _, hc, .code _ _, _ => by simp [has_closure] at hc
  | _, _, _, _, .prop _ _ _ _, h2 => by
    cases h2 with
    | prim h => simp [IsPrim] at h
    | prop => simp only [trV]
  | _, _, _, _, .set he _, h2 => by
    cases h2 with
    | prim h => simp [IsPrim] at h
    | set he' _ => simp only [trV, ← he, ← he']
  | _, _, _, _, .map hA _ _ _, h2 => by
    cases h2 with
    | prim h => simp [IsPrim] at h
    | map hA' _ _ _ => simp only [trV, ← hA, ← hA']
/-- `vr_det` of each value. -/
theorem vrs_det {K : Id → Option Id} {C : Codes} (D : List Data) : ∀ {vs as bs : List Value},
    any_has_closure vs = false → VRs K C vs as → VRs K C vs bs → as.map (trV D) = bs.map (trV D)
  | _, _, _, _, .nil, .nil => rfl
  | _, _, _, hc, .cons h hs, .cons h' hs' => by
    simp only [any_has_closure, Bool.or_eq_false_iff] at hc
    rw [List.map_cons, List.map_cons, vr_det D hc.1 h h', vrs_det D hc.2 hs hs']
end

/-- The kinds of results whose lowering is one value of Logos: that of the code of a function
value, that of a kind whose equality the lowering keeps, and any other kind of values without
function values, which `VK` takes as `VR`. -/
def detK (E : Id → Bool) : LK → Bool
  | .code _ => true
  | k => eqLK E k || k.plain

/-- **A result is lowered to one value of Logos.** Two values of the type `T` that the value `r` of
the kind `k` and of the first-order type `U` is lowered to, or that a function value of the kind
of a dispatcher is, are the same value of Logos. -/
theorem vk_det {G : Graph} {O : Oracle} (hO : O.Sound) {R : InputRead} {P : Program} {S : LSig}
    {c : Ty → Value → Int} (hcd : cd = fun T => c (erase T)) {Cd : Id → Value → Prop} {CT : DCodes} {dT : Id → Ty}
    (hct : CT.plain = false ∧ ∀ h j, CT.ct h j = true → ∃ T v, erase T = erase (dT h) ∧ cd T v = j)
    (hC : ClassCodes O R.program cd)
    (hsim : LinkSim G O P R.program S (codesT cd) Cd CT) {D : List Data} (hD : DataOk D)
    (hPD : ProgData D P) {T U : Ty} {k : LK} (hk : detK S.eqSorts k = true)
    (hU : (∃ h, k = .code h) ∨ (foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program))
      (erase U) = true ∧ EqTy D T)) {r a b : Value} (hr : TR O R.program (erase U) r r)
    (hclo : ∀ h, k = .code h → ∃ ps e env, r = .ClosureV ps e env)
    (hH : Has S.kinds Cd k r) (ha : VK S.ctors (codesT cd) k r a CT)
    (hb : VK S.ctors (codesT cd) k r b CT) (haT : HasV D a T) (hbT : HasV D b T) :
    trV D a = trV D b := by
  rcases hU with ⟨h, rfl⟩ | ⟨hfo, hE⟩
  · obtain ⟨ps, e, env, rfl⟩ := hclo h rfl
    obtain ⟨j1, B1, rfl, hj1, hb1⟩ := vk_code_clo ha
    obtain ⟨j2, B2, rfl, hj2, hb2⟩ := vk_code_clo hb
    obtain ⟨T1, v1, hT1, hc1⟩ := hct.2 _ _ (codesAt_ct_of hct.1 hj1)
    obtain ⟨T2, v2, hT2, hc2⟩ := hct.2 _ _ (codesAt_ct_of hct.1 hj2)
    obtain ⟨T1', h1⟩ := codes_some (codesAt_le _ _ _ _ _ hj1) hb1
    obtain ⟨T2', h2⟩ := codes_some (codesAt_le _ _ _ _ _ hj2) hb2
    have e1 := (hC (h1.trans hc1.symm)).1
    have e2 := (hC (h2.trans hc2.symm)).1
    have : j1 = j2 := by
      rw [← h1, ← h2, hcd]
      show c (erase T1') _ = c (erase T2') _
      rw [e1, e2, hT1, hT2]
    rw [this]
  · have hv := tr_valTy_r hr
    have hnc := fo_no_closure hfo hv
    by_cases hq : eqLK S.eqSorts k = true
    · have h1 := value_eq_canonD (n := 0) hO.toSoundRest hfo hv hv
      have h2 := hsim.eqk k hq hH hH ha hb h1
      rw [value_eq_hasV hD hO P hPD hE haT hbT] at h2
      simpa using h2
    · have hp : k.plain = true ∨ ∃ h, k = .code h := by
        cases k <;> simp_all [detK]
      rcases hp with hp | ⟨h, rfl⟩
      · exact vr_det D hnc (vr_of_vk hp ha) (vr_of_vk hp hb)
      · obtain ⟨ps, e, env, rfl⟩ := hclo h rfl
        simp [has_closure] at hnc

/-! ## The arguments -/

mutual
/-- The type `T` of the query is one of arguments of the kind `k`: a map of primitive keys and
values is of the types of these, a tuple is of the types of its components, and a value of a
datatype is of one of `S`, whose fields hold no sets nor maps, and a code is an integer. So an argument is a lowering of
the value of the input that the graph applies the function value to, or a map with the lookups of
one (`arg_lowered`). -/
def argKindB (S : List Id) (k : LK) (T : Ty) : Bool :=
  match k with
  | .mset (.prim _) => true
  | .mmap (.prim p) (.prim q) => match T with
    | .MapType A B => p.isTy A && q.isTy B && plainQField [] A && plainQField [] B
    | _ => false
  | .tuple ks => match T with
    | .TupleType Ts => argKindsB S ks Ts
    | _ => false
  | .data _ => plainQField S T
  | .code _ => (T matches .IntegerType)
  | .int | .prim | .bool | .real | .bv _ _ | .str | .wrap _ | .char | .unit | .sbv _
  | .fn _ _ | .fp _ _ | .rm => true
  | _ => false
/-- `argKindB` of each kind and type. -/
def argKindsB (S : List Id) : List LK → List Ty → Bool
  | [], [] => true
  | k :: ks, T :: Ts => argKindB S k T && argKindsB S ks Ts
  | _, _ => false
end

theorem pk_hasV {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {D : List Data} {p : PK} {A : Ty} (hA : p.isTy A = true) {v : Value}
    (h : Has T Cd (EK.prim p).lk v) : HasV D v A := by
  obtain rfl := PK.isTy_eq hA
  cases p <;> cases h <;> simp only [PK.ty]
  · trivial
  · trivial
  · next h => exact real_hasV h.1 h.2
  · next h => exact ⟨rfl, rfl, h⟩
  · next h => simpa only [HasV] using h

/-- The entries that a map of primitive keys and values is lowered to are its entries. -/
theorem ventries_prim {K : Id → Option Id} {C : Codes} {p q : PK} :
    ∀ {ys es : List MapEntry}, VEntries K C (.prim p) (.prim q) ys es → es = ys
  | [], [], _ => rfl
  | .MapEntry a b :: ys, .MapEntry a' b' :: es, h => by
    obtain ⟨⟨-, rfl⟩, ⟨-, rfl⟩, h⟩ := h
    rw [ventries_prim h]
  | [], _ :: _, h | .MapEntry _ _ :: _, [], h => by simp [PwE] at h

mutual
/-- The values of the types of `plainQField` hold no sets nor maps. -/
theorem noColl_plainQ {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (v : Value) (T : Ty), plainQField S T = true → HasV D v T → NoColl v
  | .ADTV _ _ vs, T, hT, h => by
    cases T <;> try simp [HasV] at h
    case ADTType s args =>
    cases args with
    | cons _ _ => simp [plainQField] at hT
    | nil =>
    simp only [HasV] at h
    obtain ⟨-, d, i, fs, hc, hd, hvs⟩ := h
    simp only [plainQField, List.contains_iff_mem] at hT
    have hp := List.all_eq_true.mp hS s hT
    simp only [plainData] at hp
    split at hp
    · next d0 hd0 =>
      obtain ⟨hd0m, hd0n⟩ := findData_spec hd0
      have := data_eq_of_name hD.nodup (findCtor_spec hc).1 hd0m (hd.trans hd0n.symm)
      subst this
      have hfs := List.all_eq_true.mp (List.all_eq_true.mp hp _ (List.mem_of_getElem? (findCtor_spec hc).2))
      refine noColls_plainQ hD hS vs (fs.map Prod.snd) (plainQFields_iff.mpr fun T hT => ?_) hvs
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hT
      exact hfs f hf
    · cases hp
  | .TupleV vs, T, hT, h => by
    cases T <;> simp only [HasV] at h
    exact noColls_plainQ hD hS vs _ hT h.2
  | .SetV _ _, T, hT, h | .MapV _ _ _ _, T, hT, h | .PropV _ _, T, hT, h
  | .BagV _ _, T, hT, h => by cases T <;> simp [HasV, plainQField] at h hT
  | .IntV _, _, _, _ | .BoolV _, _, _, _ | .UnitV, _, _, _ | .CharV _, _, _, _ | .RealV _ _, _, _, _
  | .StringV _, _, _, _ | .BVV _ _ _, _, _, _ | .FPV _ _ _, _, _, _ | .RoundingModeV _, _, _, _
  | .ClosureV _ _ _, _, _, _ => by simp [NoColl]
/-- `noColl_plainQ` position by position. -/
theorem noColls_plainQ {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ (vs : List Value) (Ts : List Ty), plainQFields S Ts = true → HasVs D vs Ts → NoColls vs
  | [], _, _, _ => by simp [NoColls]
  | v :: vs, [], _, h => by simp [HasVs] at h
  | v :: vs, T :: Ts, hT, h => by
    simp only [plainQFields, Bool.and_eq_true] at hT
    simp only [HasVs] at h
    exact ⟨noColl_plainQ hD hS v T hT.1 h.1, noColls_plainQ hD hS vs Ts hT.2 h.2⟩
end

theorem eq_of_canonD_prim {a b : Value} (hp : IsPrim a = true) (h : canonD b = a) : b = a := by
  cases a <;> simp only [IsPrim, Bool.false_eq_true] at hp <;> cases b <;>
    simp only [canonD, reduceCtorEq] at h <;> first | exact h | rfl

mutual
/-- What a value is lowered to, without sets nor maps, is any value of its normal form: the two are
the same but for the type arguments of the constructions in them. -/
theorem vr_canon_right {K : Id → Option Id} {C : Codes} : ∀ {x a b : Value}, VR K C x a →
    NoColl a → canonD a = canonD b → VR K C x b
  | _, _, b, .tuple hs, hN, h => by
    cases b <;> simp only [canonD, reduceCtorEq, Value.TupleV.injEq] at h
    exact .tuple (vrs_canon_right hs hN h)
  | _, _, b, .adt hc hs, hN, h => by
    cases b <;> simp only [canonD, reduceCtorEq, Value.ADTV.injEq, true_and] at h
    obtain ⟨rfl, h⟩ := h
    exact .adt hc (vrs_canon_right hs hN h)
  | _, _, _, .code h1 h2, _, h => by obtain rfl := eq_int_of_canonD h; exact .code h1 h2
  | _, _, _, .prop _ _ _ _, hN, _ | _, _, _, .set _ _, hN, _ | _, _, _, .map _ _ _ _, hN, _ => by
    simp [NoColl] at hN
  | x, _, b, .prim hp, _, h => by
    rw [canonD_prim hp] at h
    rw [eq_of_canonD_prim hp h.symm]
    exact .prim hp
/-- `vr_canon_right` position by position. -/
theorem vrs_canon_right {K : Id → Option Id} {C : Codes} : ∀ {xs as bs : List Value},
    VRs K C xs as → NoColls as → canonDs as = canonDs bs → VRs K C xs bs
  | _, _, bs, .nil, _, h => by cases bs <;> simp [canonDs] at h; exact .nil
  | _, _, bs, .cons hr hs, hN, h => by
    cases bs <;> simp only [canonDs, reduceCtorEq, List.cons.injEq] at h
    exact .cons (vr_canon_right hr hN.1 h.1) (vrs_canon_right hs hN.2 h.2)
end

mutual
/-- The codes in a value of the normal form of `a` are those in `a`. -/
theorem df_canon_right {CT : DCodes} : ∀ {k : LK} {x a b : Value}, DF CT k x a →
    canonD a = canonD b → DF CT k x b
  | _, _, a, b, .code hj, h => .code fun ps e env j hx hb => by
    subst hb
    exact hj ps e env j hx (eq_int_of_canonD h.symm)
  | _, _, a, b, .tuple hs, h => .tuple fun vs vs' hx hb => by
    subst hb
    cases a <;> simp only [canonD, reduceCtorEq, Value.TupleV.injEq] at h
    exact dfs_canon_right (hs vs _ hx rfl) h
  | _, _, _, b, .data hc hs, h => by
    cases b <;> simp only [canonD, reduceCtorEq, Value.ADTV.injEq, true_and] at h
    exact .data hc (dfs_canon_right hs h.2)
  | _, _, a, b, .dataNo hv, h => .dataNo fun c tps vs c' tps' vs' hx hb => by
    subst hb
    cases a <;> simp only [canonD, reduceCtorEq] at h
    exact hv _ _ _ _ _ _ hx rfl
  | _, _, _, _, .other h1 h2 h3, _ => .other h1 h2 h3
  | _, _, _, _, .noClo hn, _ => .noClo hn
/-- `df_canon_right` position by position. -/
theorem dfs_canon_right {CT : DCodes} : ∀ {ks : List LK} {xs as bs : List Value}, DFs CT ks xs as →
    canonDs as = canonDs bs → DFs CT ks xs bs
  | _, _, _, bs, .nil, h => by cases bs <;> simp [canonDs] at h; exact .nil
  | _, _, _, bs, .cons hd hs, h => by
    cases bs <;> simp only [canonDs, reduceCtorEq, List.cons.injEq] at h
    exact .cons (df_canon_right hd h.1) (dfs_canon_right hs h.2)
end

theorem canonDE_prim : ∀ {es : List MapEntry},
    (∀ a b, MapEntry.MapEntry a b ∈ es → IsPrim a = true ∧ IsPrim b = true) → canonDE es = es
  | [], _ => rfl
  | .MapEntry a b :: es, h => by
    rw [canonDE, canonD_prim (h a b (.head _)).1, canonD_prim (h a b (.head _)).2,
      canonDE_prim fun a b hm => h a b (.tail _ hm)]

theorem ofV_prim {p : PK} {v : Value} (h : p.ofV v) : IsPrim v = true := by
  cases p <;> simp only [PK.ofV] at h
  · obtain ⟨_, rfl⟩ := h; rfl
  · obtain ⟨_, rfl⟩ := h; rfl
  · obtain ⟨_, _, rfl⟩ := h; rfl
  · obtain ⟨_, rfl⟩ := h; rfl
  · obtain ⟨_, rfl⟩ := h; rfl

theorem hasV_pk_prim {D : List Data} {p : PK} {A : Ty} (hA : p.isTy A = true) {v : Value}
    (h : HasV D v A) : IsPrim v = true := by
  obtain rfl := PK.isTy_eq hA
  cases p <;> cases v <;> simp_all [PK.ty, HasV, IsPrim]

mutual
/-- An argument `v` of the query of the normal form of `v''`, which `x` is lowered to, is the same
value of Logos as one that `x` is lowered to. -/
theorem arg_lowered {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {CT : DCodes} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) : ∀ {k : LK} {A : Ty} {x v'' v : Value},
    argKindB S k A = true → Has T Cd k x → VK K C k x v'' CT → canonD v'' = canonD v → HasV D v A →
    ∃ w, VK K C k x w CT ∧ canonD w = canonD v ∧ HasV D w A ∧ trV D w = trV D v
  | .tuple ks, A, x, v'', v, hkA, hx, h, hs, hv => by
    cases A <;> simp only [argKindB, Bool.false_eq_true] at hkA
    case TupleType As =>
    cases x <;> cases v'' <;> simp only [VK] at h
    cases v <;> simp only [canonD, reduceCtorEq, Value.TupleV.injEq] at hs
    simp only [HasV] at hv
    obtain ⟨ws, h1, h2, h3, h4⟩ := args_lowered hD hS hkA hx h hs (hasVs_iff.mp hv.2)
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hv.1.2
    refine ⟨.TupleV ws, by simpa only [VK] using h1, by simp only [canonD, h2],
      by simp only [HasV]; exact ⟨hv.1, hasVs_iff.mpr h3⟩, ?_⟩
    rw [trV_tuple hD hd h3, trV_tuple hD hd (hasVs_iff.mp hv.2), h4]
  | .mset (.prim p), A, x, v'', v, _, hx, h, hs, hv => by
    refine ⟨v, ?_, rfl, hv, rfl⟩
    cases x <;> cases v'' <;> simp only [VK] at h
    cases v <;> try (simp only [canonD, reduceCtorEq] at hs; done)
    have he := canonD_set_eq.mp hs
    have hpr : ∀ {a b : Value}, IsPrim a = true → canonD b = canonD a → b = a := fun hp h =>
      eq_of_canonD_prim hp (h.trans (canonD_prim hp))
    simp only [VK]
    refine ⟨fun y hy => ?_, fun z hz => ?_⟩
    · obtain ⟨y', hy', hp, rfl⟩ := h.1 y hy
      obtain ⟨z, hz, hyz⟩ := he.1 _ hy'
      exact ⟨z, hz, hp, hpr (ofV_prim hp) hyz⟩
    · obtain ⟨y', hy', hyz⟩ := he.2 z hz
      obtain ⟨y, hy, hp, rfl⟩ := h.2 y' hy'
      exact ⟨_, hy, hp, hpr (ofV_prim hp) hyz.symm⟩
  | .mmap (.prim p) (.prim q), A, x, v'', v, hkA, hx, h, hs, hv => by
    simp only [argKindB] at hkA
    split at hkA
    swap
    · cases hkA
    next A B =>
    simp only [Bool.and_eq_true] at hkA
    obtain ⟨⟨⟨hpA, hqB⟩, hqA'⟩, hqB'⟩ := hkA
    obtain ⟨A1, B1, ys, d, rfl, hA1, hB1, hFA, hFB, hKI, hd, hys⟩ := hasV_map hv
    cases hx with
    | @mmap _ _ A0 B0 xs d0 hxk hxw hxd _ _ _ =>
    cases v'' with
    | MapV A2 B2 es d2 =>
      have h' := h
      simp only [VK] at h
      obtain ⟨⟨hdp, hdd⟩, zs, hsub, -, hent, -⟩ := h
      obtain rfl := ventries_prim hent
      have hes : ∀ e ∈ es, HasV D (entKey e) A ∧ HasV D (entVal e) B := by
        rintro ⟨a, b⟩ he
        exact ⟨pk_hasV hpA (hxk a b (hsub he)), pk_hasV hqB (hxw a b (hsub he))⟩
      have hprim : ∀ {l : List MapEntry}, (∀ e ∈ l, HasV D (entKey e) A ∧ HasV D (entVal e) B) →
          canonDE l = l := fun hl => canonDE_prim fun a b hm =>
        ⟨hasV_pk_prim hpA (hl _ hm).1, hasV_pk_prim hqB (hl _ hm).2⟩
      have hs' := hs
      simp only [canonD, Value.MapV.injEq, true_and, hprim hes, hprim hys,
        canonD_prim (hasV_pk_prim hqB hd), canonD_prim (hdd ▸ ofV_prim hdp : IsPrim d2 = true)] at hs'
      obtain ⟨-, rfl⟩ := hs'
      have hEq : EqTy D A ∧ EqTy D B := by
        simp only [HasV] at hv
        exact hv.2.2.2.2.1.2
      have hwT : HasV D (.MapV A1 B1 es d2) (.MapType A B) :=
        hasV_map_of' hA1 hB1 hFA hFB hKI hEq.1 hEq.2 hd hes
      have hwc : canonD (.MapV A1 B1 es d2) = canonD (.MapV A1 B1 ys d2) := by
        rw [← hs]; simp only [canonD]
      have hq : qArg [] (.MapType A B) = true := by
        simp only [qArg, Bool.and_eq_true]; exact ⟨qArg_plain hqA', qArg_plain hqB'⟩
      exact ⟨_, by simpa only [VK] using h', hwc, hwT, (trV_canonD hD hwT hv
        (foV_qArg hD rfl _ _ hq hwT) (foV_qArg hD rfl _ _ hq hv)).mpr hwc⟩
    | _ => simp [VK] at h
  | .data s, A, x, v'', v, hkA, _, h, hs, hv => by
    refine ⟨v, ?_, rfl, hv, rfl⟩
    have hN : NoColl v'' := (noColl_canonD _).mp (hs ▸ (noColl_canonD _).mpr
      (noColl_plainQ hD hS v A hkA hv))
    obtain ⟨h1, h2⟩ := vk_data.mp h
    exact vk_data.mpr ⟨vr_canon_right h1 hN hs, h2.imp_right fun h2 => df_canon_right h2 hs⟩
  | .code g, A, x, v'', v, hkA, _, h, hs, hv => by
    cases A <;> simp only [argKindB, Bool.false_eq_true] at hkA
    refine ⟨v, ?_, rfl, hv, rfl⟩
    cases v <;> simp only [HasV] at hv
    obtain rfl := eq_int_of_canonD hs.symm
    exact h
  | .int, A, x, v'', v, _, hx, h, hs, hv | .prim, A, x, v'', v, _, hx, h, hs, hv
  | .bool, A, x, v'', v, _, hx, h, hs, hv | .real, A, x, v'', v, _, hx, h, hs, hv
  | .bv _ _, A, x, v'', v, _, hx, h, hs, hv | .str, A, x, v'', v, _, hx, h, hs, hv => by
    refine ⟨v, ?_, rfl, hv, rfl⟩
    have hp := has_primLike rfl hx
    obtain rfl := vk_primLike_eq rfl hp h
    exact vr_canon_right h (noColl_of_plain (plain_of_prim hp)) hs
  | .wrap _, A, x, v'', v, _, _, h, hs, hv => by
    refine ⟨v, ?_, rfl, hv, rfl⟩
    simp only [VK] at h ⊢
    obtain ⟨i, tps, rfl, rfl⟩ := h
    cases v <;> simp only [canonD, canonDs, reduceCtorEq, Value.ADTV.injEq, true_and] at hs
    rename_i vs
    obtain ⟨rfl, hs⟩ := hs
    match vs, hs with
    | [w], hs =>
      simp only [canonDs, List.cons.injEq, and_true] at hs
      obtain rfl := eq_int_of_canonD (hs ▸ rfl : canonD (.IntV i) = canonD w)
      exact ⟨i, _, rfl, rfl⟩
    | [], hs => simp [canonDs] at hs
    | _ :: _ :: _, hs => simp [canonDs] at hs
  | .unit, A, x, v'', v, _, _, h, hs, hv => by
    refine ⟨v, ?_, rfl, hv, rfl⟩
    simp only [VK] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    cases v <;> simp only [canonD, canonDs, reduceCtorEq, Value.TupleV.injEq] at hs
    rename_i vs
    cases vs <;> simp [canonDs] at hs
    exact ⟨rfl, rfl⟩
  | .fn _ _, A, x, v'', v, _, _, h, hs, hv => by
    refine ⟨v, ?_, rfl, hv, rfl⟩
    simp only [VK] at h ⊢
    obtain ⟨j, ps, h1, rfl, h2⟩ := h
    exact ⟨j, ps, h1, eq_clo_of_canonD hs, h2⟩
  | .char, A, x, v'', v, _, _, h, hs, hv | .sbv _, A, x, v'', v, _, _, h, hs, hv
  | .fp _ _, A, x, v'', v, _, _, h, hs, hv | .rm, A, x, v'', v, _, _, h, hs, hv => by
    refine ⟨v, ?_, rfl, hv, rfl⟩
    simp only [VK] at h ⊢
    obtain ⟨y, rfl, rfl⟩ := h
    refine ⟨y, rfl, ?_⟩
    cases v <;> simp_all [canonD]
  | .any, A, _, _, _, hkA, _, _, _, _ | .set _, A, _, _, _, hkA, _, _, _, _
  | .map _ _, A, _, _, _, hkA, _, _, _, _ | .tupd _ _, A, _, _, _, hkA, _, _, _, _
  | .mset (.wrap _), A, _, _, _, hkA, _, _, _, _ | .mset (.data _), A, _, _, _, hkA, _, _, _, _
  | .mset (.set _), A, _, _, _, hkA, _, _, _, _ | .mmap (.wrap _) _, A, _, _, _, hkA, _, _, _, _
  | .mmap (.data _) _, A, _, _, _, hkA, _, _, _, _ | .mmap (.set _) _, A, _, _, _, hkA, _, _, _, _
  | .mmap (.prim _) (.wrap _), A, _, _, _, hkA, _, _, _, _
  | .mmap (.prim _) (.data _), A, _, _, _, hkA, _, _, _, _
  | .mmap (.prim _) (.set _), A, _, _, _, hkA, _, _, _, _ => by simp [argKindB] at hkA
/-- `arg_lowered` of each argument. -/
theorem args_lowered {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {CT : DCodes} {D : List Data} (hD : DataOk D) {S : List Id}
    (hS : S.all (plainData D S) = true) :
    ∀ {ks : List LK} {As : List Ty} {xs vs'' vs : List Value}, argKindsB S ks As = true →
      Has T Cd (.tuple ks) (.TupleV xs) → VKs K C ks xs vs'' CT →
      canonDs vs'' = canonDs vs → List.Forall₂ (HasV D) vs As →
      ∃ ws, VKs K C ks xs ws CT ∧ canonDs ws = canonDs vs ∧ List.Forall₂ (HasV D) ws As ∧
        ws.map (trV D) = vs.map (trV D)
  | [], [], [], _, [], _, _, _, _, _ => ⟨[], trivial, rfl, .nil, rfl⟩
  | k :: ks, A :: As, x :: xs, v'' :: vs'', v :: vs, hA, hH, h, hs, .cons hv hvs => by
    cases hH with
    | tupleCons hx hxs =>
    simp only [argKindsB, Bool.and_eq_true] at hA
    simp only [VKs] at h
    simp only [canonDs, List.cons.injEq] at hs
    obtain ⟨w, h1, h2, h3, h4⟩ := arg_lowered hD hS hA.1 hx h.1 hs.1 hv
    obtain ⟨ws, g1, g2, g3, g4⟩ := args_lowered hD hS hA.2 hxs h.2 hs.2 hvs
    exact ⟨w :: ws, by simp only [VKs]; exact ⟨h1, g1⟩, by simp only [canonDs, h2, g2], .cons h3 g3,
      by simp only [List.map_cons, h4, g4]⟩
  | _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _ => by simp [VKs] at h
  | [], _, _ :: _, _, _, _, hH, _, _, _ => by cases hH
  | _ :: _, _, [], _, _, _, hH, _, _, _ => by cases hH
  | [], _ :: _, _, _, _, hA, _, _, _, _ => by simp [argKindsB] at hA
  | _ :: _, [], _, _, _, hA, _, _, _, _ => by simp [argKindsB] at hA
end

/-! ## The environment of the body -/

/-- The variables of the body of a lambda of the parameters `ps`, of the kinds `ks`, with those of
the equation of its body: the parameters, which are `ys` there, and otherwise those of `Γ`. -/
def lamBodyCtx (Γ : Id → Option (Expr × LK)) (ps ys : List Id) (ks : List LK) :
    Id → Option (Expr × LK) := fun z =>
  match (ps.zip (ys.zip ks)).lookup z with
  | some (y, k) => some (.Variable y, k)
  | none => Γ z

theorem lookup_params {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {CT : DCodes}
    (vars1 vars2 : List Binding) : ∀ {ps ys : List Id} {ks : List LK} {vs vs' : List Value}
    {bs1 bs2 : List Binding}, ys.Nodup → Has T Cd (.tuple ks) (.TupleV vs) → VKs K C ks vs vs' CT →
      bind_all ps vs = .Ok bs1 → bind_all ys vs' = .Ok bs2 → ∀ z,
      (∀ y k, (ps.zip (ys.zip ks)).lookup z = some (y, k) → ∃ v v', Has T Cd k v ∧ VK K C k v v' CT ∧
        lookup_var (append_env bs1 vars1) z = .Ok v ∧ lookup_var (append_env bs2 vars2) y = .Ok v') ∧
      ((ps.zip (ys.zip ks)).lookup z = none → z ∉ ps)
  | [], [], _, [], _, _, _, _, _, _, _, _, _ => by simp
  | [], _, _, _ :: _, _, _, _, _, _, _, h, _, _ => by simp [bind_all] at h
  | _ :: _, _, _, [], _, _, _, _, _, _, h, _, _ => by simp [bind_all] at h
  | _, _, [], _ :: _, _, _, _, _, h, _, _, _, _ => by cases h
  | _, _, _ :: _, [], _, _, _, _, h, _, _, _, _ => by cases h
  | _, _, _ :: _, _ :: _, [], _, _, _, _, h, _, _, _ => by simp [VKs] at h
  | _, [], _, _, _ :: _, _, _, _, _, _, _, h, _ => by simp [bind_all] at h
  | _, _ :: _, _, _, [], _, _, _, _, _, _, h, _ => by simp [bind_all] at h
  | p :: ps, y :: ys, k :: ks, v :: vs, v' :: vs', bs1, bs2, hn, hH, hVK, h1, h2, z => by
    cases hH with
    | tupleCons hk hr =>
    simp only [VKs] at hVK
    simp only [bind_all] at h1 h2
    cases hr1 : bind_all ps vs with
    | Stuck => rw [hr1] at h1; cases h1
    | OutOfFuel => rw [hr1] at h1; cases h1
    | Ok b1 =>
    cases hr2 : bind_all ys vs' with
    | Stuck => rw [hr2] at h2; cases h2
    | OutOfFuel => rw [hr2] at h2; cases h2
    | Ok b2 =>
    rw [hr1] at h1; rw [hr2] at h2
    cases h1; cases h2
    rw [List.nodup_cons] at hn
    obtain ⟨ih1, ih2⟩ := lookup_params vars1 vars2 hn.2 hr hVK.2 hr1 hr2 z
    by_cases hz : z = p
    · subst hz
      refine ⟨fun y' k' h => ?_, fun h => by simp at h⟩
      simp only [List.zip_cons_cons, List.lookup_cons, beq_self_eq_true, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨v, v', hk, hVK.1, by simp [append_env, lookup_var], by simp [append_env, lookup_var]⟩
    · have hz' : (z == p) = false := by simpa using hz
      simp only [List.zip_cons_cons, List.lookup_cons, hz']
      refine ⟨fun y' k' h => ?_, fun h => by simp [hz, ih2 h]⟩
      obtain ⟨w, w', hw, hvk, e1, e2⟩ := ih1 y' k' h
      have hy : y' ≠ y := by
        rintro rfl
        have hm := List.of_mem_zip (Inox.Lowered.mem_of_lookup h)
        exact hn.1 (List.of_mem_zip hm.2).1
      refine ⟨w, w', hw, hvk, ?_, ?_⟩
      · simpa [append_env, lookup_var, Ne.symm hz, hz] using e1
      · simpa [append_env, lookup_var, Ne.symm hy, hy] using e2

/-- The parameters of a lambda and the variables that it captures, at arguments and the values
that these are lowered to. -/
theorem envOk_lamBody {G : Graph} {O : Oracle} {P : Program} {K : Id → Option Id} {C : Codes}
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {CT : DCodes} {B : Int}
    {Γ : Id → Option (Expr × LK)} {vars1 vars2 : List Binding} {tys tys' : List TypeBinding}
    (hE : EnvOk G O P K C T Cd B Γ (.Env tys vars1) (.Env tys' vars2) CT) {ps ys : List Id}
    (hΓ : ∀ z e k, z ∉ ps → Γ z = some (e, k) → ∃ y, e = .Variable y ∧ y ∉ ys)
    {ks : List LK} (hn : ys.Nodup) {vs vs' : List Value}
    {bs1 bs2 : List Binding} (hH : Has T Cd (.tuple ks) (.TupleV vs)) (hVK : VKs K C ks vs vs' CT)
    (h1 : bind_all ps vs = .Ok bs1) (h2 : bind_all ys vs' = .Ok bs2) :
    EnvOk G O P K C T Cd B (lamBodyCtx Γ ps ys ks) (.Env tys (append_env bs1 vars1))
      (.Env tys' (append_env bs2 vars2)) CT := by
  intro z e k hz
  obtain ⟨hs, hno⟩ := lookup_params vars1 vars2 hn hH hVK h1 h2 z
  unfold lamBodyCtx at hz
  split at hz
  · next y k' hl =>
    cases hz
    obtain ⟨v, v', hv, hk, e1, e2⟩ := hs y k hl
    refine ⟨v, e1, hv, v', hk, fun f _ => ?_⟩
    rw [fevalA]
    exact e2
  · next hl =>
    obtain ⟨y, rfl, hy⟩ := hΓ z e k (hno hl) hz
    obtain ⟨v, e1, hv, v', hvk, e2⟩ := hE z _ k hz
    refine ⟨v, ?_, hv, v', hvk, fun f hf => ?_⟩
    · simp only [env_vars] at e1 ⊢
      rw [lookup_bind_not vars1 h1 (hno hl), e1]
    · have := e2 f hf
      rw [fevalA] at this ⊢
      simp only [env_vars] at this ⊢
      rw [lookup_bind_not vars2 h2 hy, this]

/-! ## The applications of the lambda run its body -/

section Runs
open Inox.Rules Smtm Inox.Model Inox.Extend

/-- The kind of the values of a type whose values are lowered to themselves: a primitive value of the
type is of it (`has_primRes`). -/
def primRes : Ty → Option LK
  | .IntegerType => some .int
  | .BooleanType => some .bool
  | .RealType => some .real
  | .StringType => some .str
  | .BVType false w => some (.bv false w)
  | _ => none

/-- A primitive value of the type `U` that is lowered to `v'` is so at the kind of `U`. -/
theorem has_primRes {P : Program} {O : Oracle} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} {K : Id → Option Id} {C : Inox.Lowered.Codes} {CT : DCodes} {U : Ty} {k : LK}
    (hU : primRes U = some k) {v v' : Value} (hv : TR O P U v v)
    (h : VK K C .prim v v' CT) : Has T Cd k v ∧ VK K C k v v' CT := by
  have hb := tr_valTy_r hv
  cases U <;> simp only [primRes, reduceCtorEq, Option.some.injEq] at hU
  case BVType s w =>
    cases s <;> simp only [reduceCtorEq, Option.some.injEq] at hU
    subst hU
    cases v <;> simp only [valTy, baseV, value_in_range, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, Bool.false_eq_true] at hb
    obtain ⟨⟨rfl, rfl⟩, hw, h0, h1⟩ := hb
    rw [pow2_eq (Int.le_of_lt hw)] at h1
    exact ⟨.bv ⟨hw, h0, h1⟩, h⟩
  all_goals
    subst hU
    cases v <;> simp only [valTy, baseV, value_in_range, Bool.and_eq_true, decide_eq_true_eq,
      Bool.false_eq_true] at hb
    refine ⟨?_, h⟩
  · exact .int _
  · exact .bool _
  · exact .real hb
  · exact .str (bound_of_valid_chars hb)

/-- What a computed check says of a lambda of the query: the body `b` of the lambda of the
parameters `ps`, whose applications `h` calls, is lowered to the body of the equation of `q`, whose
parameters after the code are `xs`. -/
structure LamLow (R : InputRead) (L : Link) (D : List Data) (q : LamCode) (h : Id)
    (ps : List Param) (b : Expr) (Γ : Id → Option (Expr × LK)) (xs : List (Id × Ty))
    (Ts : List Ty) (U : Ty) (ks : List LK) (k : LK) : Prop where
  params : (sigOf q.eq).params.tail = xs
  ty : L.appTy R h = some (.FunctionType Ts U)
  kinds : (L.sig R).apps h = some (ks, k)
  args : argKindsB (plainDatas D) ks (xs.map Prod.snd) = true
  plain : (plainDatas D).all (plainData D (plainDatas D)) = true
  nodup : (xs.map Prod.fst).Nodup
  ctx : ∀ z e k, z ∉ param_ids ps → Γ z = some (e, k) → ∃ y, e = .Variable y ∧ y ∉ xs.map Prod.fst
  low : ∃ k0, Lowers (L.sig R) (lamBodyCtx Γ (param_ids ps) (xs.map Prod.fst) ks) b
    (Inox.Bridge.bodyOf q.eq) k0 ∧ (k0 = k ∨ k0 = .prim ∧ primRes (erase U) = some k)
  det : detK (L.sig R).eqSorts k = true
  res : (∃ h', k = .code h') ∨ (foTy (pSs R.program) (foSorts (pCs R.program) (pSs R.program))
    (erase U) = true ∧ EqTy D (sigOf q.eq).ret)

/-- Results of kinds of dispatchers are closures. -/
theorem clo_of_code {O : Oracle} {R : InputRead} {L : Link} {h : Id} {r : Value}
    (hr : CodeTy O R L h r) : ∃ ps e env, r = .ClosureV ps e env := codeTy_clo hr

/-- A call of a function that neither the graph nor the program has gives no value. -/
theorem fcall_none {G : Graph} {O : Oracle} {P : Program} {n : Int} {f : Id} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value} {a : Value} (hG : G f = none)
    (hno : match P with | .Program fs _ _ _ _ _ => ∀ fd, lookup_fun fs f ≠ .Ok fd) :
    fcall G O P n f tps tenv vs ≠ .Ok a := by
  intro h
  rw [fcallA] at h
  split at h
  · cases h
  · rw [hG] at h
    cases P with
    | Program fs cs ss is eq ft =>
      simp only at h hno
      split at h <;> first | cases h | exact absurd (by assumption) (hno _)

/-- **An application of the code of a lambda evaluates its body.** Where `j` is the code of a
function value `w` whose applications are those of the closure of the lambda of `ps` and `b` in the
environment `vs`, the answers `a` of the graph of the
link to `h` at `j` and the arguments `ws` are the values of the lowered body. -/
theorem runs_of_answer {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {D D' : List Data} {S : List Sig}
    {G : Graph} {P : Program} (hG : G = appGraph cd O R L (codesT cd) D')
    (hsim : LinkSim G O P R.program (L.sig R) (codesT cd) (CodeTy O R L) (linkCT cd R L))
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {q : LamCode} {h : Id}
    {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)} {xs0 : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    (hl : LamLow R L D q h ps b Γ xs0 Ts U ks k) {vs : List Binding} {w : Value} {i : Int}
    {B : Value → Prop} (hj : codesAt (linkCT cd R L) h (codesT cd) i = some B)
    (hB : B w) (hcd : CodeTy O R L h w)
    (hwr : ∀ {n as r}, fapply noGraph O R.program n w as = .Ok r →
      ∃ m, fapply noGraph O R.program m (.ClosureV ps b (.Env [] vs)) as = .Ok r)
    {tys : List TypeBinding} {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).ctors (codesT cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT cd R L))
    (hEt : EnvTy D q.ctx (.Env tys vars))
    (hbody : HasTy D S (xs0 ++ q.ctx) (Inox.Bridge.bodyOf q.eq) (sigOf q.eq).ret)
    {ws : List Value} (hws : List.Forall₂ (fun u p => HasV D u p.2) ws xs0) {a : Value}
    {gg : List Value → Result Value} (hgg : G h = some gg) (hans : gg (.IntV i :: ws) = .Ok a)
    (haT : HasV D a (sigOf q.eq).ret) :
    ∃ ws' bs m a', ArgsAs D xs0 ws ws' bs ∧
      feval G O P m (.Env tys (append_env bs vars)) (Inox.Bridge.bodyOf q.eq) = .Ok a' ∧
      trV D a' = trV D a := by
  -- the graph answers it
  have hgf : gg = wrapF (fnRes L.fg U) (appFun cd O R (L.sig R).ctors (codesT cd) L.τ L.τs L.μ
      (L.elemData R) L.fg (L.cg R) (L.argTyped R) (L.argsW cd O R (codesT cd) Ts) Ts U) := by
    rw [hG] at hgg
    simp only [appGraph, hl.ty, Option.some.injEq] at hgg
    exact hgg.symm
  obtain ⟨hC, c1, hc1, hFc⟩ := hCC
  -- the application has a value in the input
  obtain ⟨T, hT, hw, hwE⟩ := hcd
  have hTe := Option.some.inj (hT.symm.trans hl.ty)
  subst hTe
  have hjT : ∃ T0, erase T0 = erase (.FunctionType Ts U) ∧
      cd T0 w = i := by
    obtain ⟨T1, v1, hT1, hj1⟩ := linkCT_ct_inv (codesAt_ct_of rfl hj)
    obtain ⟨T2, hT2⟩ := codes_some (codesAt_le _ _ _ _ _ hj) hB
    exact ⟨T2, (hC (hT2.trans hj1.symm)).1.trans (by simpa [Link.dTy, hl.ty] using hT1), hT2⟩
  obtain ⟨u, hu⟩ := wrapF_ok (hgf ▸ hans)
  obtain ⟨as, m, r, ⟨hH, ws2, hse, hvk⟩, hr, hrr⟩ :=
    fapply_of_appFun hO hD hTW hC hjT (tr_self_of_funPlain hw) hu
  have hks : ks = Ts.map (paramKind L.τ (L.elemData R) L.fg (L.cg R)) := by
    have := (sig_apps_inv hl.kinds).2
    simp only [hl.ty, Option.bind_some, funKinds, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at this
    exact this.1.symm
  -- at arguments that are the same values of Logos, which the values of the input are lowered to
  obtain ⟨ws', hvk', hse', hwsT, hwsV⟩ := args_lowered hS.data hl.plain
    (hks ▸ hl.args) hH hvk hse (List.forall₂_map_right_iff.mpr hws)
  rw [← hks] at hH hvk'
  replace hwsT : List.Forall₂ (fun u p => HasV D u p.2) ws' xs0 :=
    List.forall₂_map_right_iff.mp hwsT
  -- the value of the body
  obtain ⟨m', hrb⟩ := hwr hr
  rw [fapplyA] at hrb
  split at hrb
  · cases hrb
  next hm =>
  split at hrb
  rotate_left
  · cases hrb
  · cases hrb
  next bs1 hbs1 =>
  obtain ⟨bs2, hbs2⟩ := bind_all_ok (ids := xs0.map Prod.fst) (vs := ws')
    (by simpa using hwsT.length_eq.symm)
  obtain ⟨k0, hlow, hk0⟩ := hl.low
  obtain ⟨hHr, r1, hr1, N, hN⟩ := hsim.low hlow (envOk_lamBody hE hl.ctx hl.nodup hH hvk'
    hbs1 hbs2) rfl _ _ hrb
  obtain ⟨hHr, hr1⟩ : Has (L.sig R).kinds (CodeTy O R L) k r ∧
      VK (L.sig R).ctors (codesT cd) k r r1 (linkCT cd R L) := by
    rcases hk0 with rfl | ⟨rfl, hU⟩
    · exact ⟨hHr, hr1⟩
    · exact has_primRes hU hrr hr1
  refine ⟨ws', bs2, N, r1, ⟨hwsT, hwsV, hbs2⟩, hN N le_rfl, ?_⟩
  -- the answer of the graph is another value that the value of the application is lowered to
  obtain ⟨-, r2, hr2, gg', hgg', hans'⟩ := hsim.app h ks k hl.kinds _
    ⟨_, hT, hw, hwE⟩ i B hj hB as ws' hH hvk' m r hr
  rw [hgg] at hgg'
  cases hgg'
  rw [hgf, wrapF_congr (appFun_congr_canonD argsRel_argsW
    (show canonDs (.IntV i :: ws') = canonDs (.IntV i :: ws) by simp only [canonDs, hse'])),
    ← hgf, hans] at hans'
  cases hans'
  have hbT := (ev hO hty hS hP.data (call_ty' hO hty hS hP N) hbody _ r1
    (envTy_bounds hEt hwsT hbs2) (hN N le_rfl)).1
  exact vk_det (dT := L.dTy R) hO hc1 ⟨rfl, fun h j hct => linkCT_ct_inv hct⟩ hC hsim hS.data
    hP.data hl.det hl.res hrr
    (fun h' hk' => by subst hk'; cases hHr with | code hc => exact clo_of_code hc)
    hHr hr1 hr2 hbT haT

/-- **The applications of a code that is an integer run the lambda.** Where the functions `h` of the
graph apply the codes, and the code of `q` is `j`. -/
theorem runsIn_of_code {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {D D' : List Data} {S : List Sig}
    {G : Graph} {P : Program} (hG : G = appGraph cd O R L (codesT cd) D')
    (hsim : LinkSim G O P R.program (L.sig R) (codesT cd) (CodeTy O R L) (linkCT cd R L))
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {q : LamCode} {h : Id}
    {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)} {c : Id} {xs : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    (hl : LamLow R L D q h ps b Γ xs Ts U ks k)
    (hpar : (sigOf q.eq).params = (c, .IntegerType) :: xs) (hname : (sigOf q.eq).name = h)
    {vs : List Binding} {w : Value} {j : Int} {B : Value → Prop}
    (hj : codesAt (linkCT cd R L) h (codesT cd) j = some B)
    (hB : B w) (hcd : CodeTy O R L h w)
    (hwr : ∀ {n as r}, fapply noGraph O R.program n w as = .Ok r →
      ∃ m, fapply noGraph O R.program m (.ClosureV ps b (.Env [] vs)) as = .Ok r)
    {tys : List TypeBinding} {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).ctors (codesT cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT cd R L)) {M : SmtModel}
    (hEt : EnvTy D q.ctx (.Env tys vars))
    (hcode : __smtx_model_eval M q.code = .Numeral j) : q.RunsIn G O P D S M tys vars := by
  intro c0 C0 xs0 s hh f ws n a hf hfc hws hres
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  -- the function value is the code of the closure
  obtain ⟨i, rfl⟩ : ∃ i, f = .IntV i := by
    cases f <;> simp [HasV] at hf
    exact ⟨_, rfl⟩
  have hi : i = j := by
    rw [hcode] at hfc
    simpa [trV] using hfc
  subst hi
  have haT : HasV D a (sigOf q.eq).ret := by
    rw [← hh.ret]
    exact sres_hasV hO hty hS hP hh.mem
      (by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws)) hres
  have hsn : s.name = h := hh.name.trans hname
  obtain ⟨gg, hgg⟩ : ∃ gg, G h = some gg := ⟨_, by rw [hG]; simp only [appGraph, hl.ty]; rfl⟩
  have hans : gg (.IntV i :: ws) = .Ok a := by
    rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · by_cases hn : n ≤ 0
      · rw [fcall_zero hn] at hres; cases hres
      · rw [fcall_graph (hsn ▸ hgg) hn] at hres
        exact hres
    · cases he
      rw [fapplyA] at hres
      · cases hres
      · intros; simp_all
  exact runs_of_answer hO hD hTW hCC hG hsim hty hS hP hl hj hB hcd hwr hE hEt hh.body hws hgg hans haT

end Runs

end Codes

/-! ## Function values that are closures -/

section Closures
open Inox.Rules Smtm Inox.Model Inox.Extend
variable {cd : Ty → Value → Int}

/-- **The applications of a closure that applies a code run the lambda.** Where the function values
of the query are closures `mkClo` (`mkTyping`), a dispatcher applies them, and the code of `q` is
that of `mkClo h` at `j`. -/
theorem runsIn_of_clo {Hs : List Ty → Ty → Id → Prop} [inst : FunTyping] (hinst : inst = mkTyping Hs)
    {O : Oracle} (hO : O.Sound) {R : InputRead} {L : Link}
    (hD : Decides O R.program) (hTW : O.TypingWF R.program) (hCC : ClassCd O R.program cd) {D D' : List Data} {S : List Sig}
    {G : Graph} {P : Program} (hG : G = appGraph cd O R L (codesT cd) D')
    (hsim : LinkSim G O P R.program (L.sig R) (codesT cd) (CodeTy O R L) (linkCT cd R L))
    (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {q : LamCode} {h : Id}
    {ps : List Param} {b : Expr} {Γ : Id → Option (Expr × LK)} {c : Id} {xs : List (Id × Ty)}
    {Ts : List Ty} {U : Ty} {ks : List LK} {k : LK}
    (hl : LamLow R L D q h ps b Γ xs Ts U ks k) {As : List Ty} {B' : Ty}
    (hpar : (sigOf q.eq).params = (c, .FunctionType As B') :: xs) (hAs : xs.map Prod.snd = As)
    (happ : ∀ s ∈ S, s.name = (sigOf q.eq).name → s.app = true)
    {vs : List Binding} {j : Int} {B : Value → Prop}
    (hj : codesAt (linkCT cd R L) h (codesT cd) j = some B)
    (hB : B (.ClosureV ps b (.Env [] vs))) (hcd : CodeTy O R L h (.ClosureV ps b (.Env [] vs)))
    {tys : List TypeBinding} {vars : List Binding} {B0 : Int}
    (hE : EnvOk G O P (L.sig R).ctors (codesT cd) (L.sig R).kinds (CodeTy O R L) B0 Γ
      (.Env [] vs) (.Env tys vars) (linkCT cd R L)) {M : SmtModel}
    (hEt : EnvTy D q.ctx (.Env tys vars)) {ps0 : List Param}
    (hcode : __smtx_model_eval M q.code = trV D (mkClo h ps0 j)) :
    q.RunsIn G O P D S M tys vars := by
  intro c0 C0 xs0 s hh f ws n a hf hfc hws hres
  have hpe := hh.params.symm.trans hpar
  simp only [List.cons.injEq, Prod.mk.injEq] at hpe
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hpe
  have haT : HasV D a (sigOf q.eq).ret := by
    rw [← hh.ret]
    exact sres_hasV hO hty hS hP hh.mem
      (by rw [hh.tys]; exact .cons hf (List.forall₂_map_right_iff.mpr hws)) hres
  subst hinst
  let _ := mkTyping Hs
  -- the function value applies the code of the closure
  obtain ⟨h', qs, i, rfl, -, hnd, hlen⟩ := mkTyping_fun hf
  obtain ⟨rfl, rfl⟩ : h' = h ∧ i = j := by
    rw [hcode] at hfc
    have hc : funCode (mkClo h' qs i) = funCode (mkClo h ps0 j) := by
      simp only [mkClo, trV] at hfc
      injection hfc
    exact mkClo_same (funCode_eq_iff.1 hc)
  obtain ⟨gg, hgg⟩ : ∃ gg, G h' = some gg := ⟨_, by rw [hG]; simp only [appGraph, hl.ty]; rfl⟩
  have hsa := happ s hh.mem hh.name
  have hans : gg (.IntV i :: ws) = .Ok a := by
    rcases hres with ⟨-, hres⟩ | ⟨-, f, xs', he, hres⟩
    · obtain ⟨-, hGn, hno, -⟩ := hP.app hh.mem hsa
      exact absurd hres (fcall_none hGn hno)
    · cases he
      rw [Inox.Lowered.fapply_mkClo hgg hnd i (hlen.trans (by
        rw [← hAs, List.length_map, hws.length_eq])) (Inox.Lowered.fapply_mkClo_fuel hres)] at hres
      exact hres
  exact runs_of_answer hO hD hTW hCC hG hsim hty hS hP hl hj hB hcd (fun h => ⟨_, h⟩) hE hEt hh.body hws hgg hans haT

end Closures

end Inox.Joined
