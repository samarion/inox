/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Certify.CallClauses
import all Cpc.Logos
import all Cpc.LogosTerm
import all Cpc.Parser
import all Cpc.SmtEval
import all Cpc.SmtModelDefs
import all Cpc.SmtValueOrder
import all Logos.Parser.Core
import all Logos.Parser.Datatypes
import all Logos.Sexp
import all Inox.Semantics

@[expose] public section

/-!
# The classes of the representations that functions build

The query has functions that return the representation that the result of a function of the input is built from
(`Inox/QuotientRead.lean`), which no class function was applied to. Its class is that of the construction that the
body of the function gives: `bodyItems` unfolds the body of a call that has a value, and takes the items of the
terms in its branches (`leaves`), each under the conditions of its branch.
-/

namespace Inox.Certify

open Eo SmtEval Smtm Inox.Fresh Inox.Extend Inox.Model Inox.Semantics Inox.Bridge

/-- The terms in the branches of `t`, with the conditions of each and the values that these have there. -/
def leaves : SmtTerm → List (List (SmtTerm × Bool) × SmtTerm)
  | .ite c a b => (leaves a).map (fun l => ((c, true) :: l.1, l.2)) ++ (leaves b).map fun l => ((c, false) :: l.1, l.2)
  | t => [([], t)]

/-- `c` with the tests of constructions decided. -/
def decided : SmtTerm → SmtTerm
  | .Apply (.DtTester s d i) x => testerR s d i x
  | c => c

/-- The test that the condition `p.1` has the value `p.2`, unless it does. -/
def condTest (p : SmtTerm × Bool) : Option SmtTerm :=
  if decided p.1 = .Boolean p.2 then none else some (if p.2 then p.1 else .not p.1)

/-- The functions of the signatures `S` with their bodies, as functions that read no representations. -/
def plainBuilts (P : Program) (S : List Sig) : List BuiltSig :=
  S.filterMap fun s => match P with
    | .Program fs _ _ _ _ _ => match lookup_fun fs s.name with
      | .Ok (.FunDef _ _ _ _ _ body) => if s.prop then none else some ⟨s.name, [], [], body⟩
      | _ => none

section Check
variable (D : List Data) (S : List Sig) (norm : SmtTerm → SmtTerm) (J : List (SmtTerm × SmtTerm))

/-- The items for the terms `ts` that select the representation of a call of a function of `Us`: those that `I`
gives the terms in the branches of its body that aren't decided against, where a call of `J` with the same normal form has a value. -/
def bodyItems (Us : List BuiltSig) (k : ClassShape) (ts : List SmtTerm)
    (I : SmtTerm → List (List SmtTerm × SmtTerm × SmtTerm)) : List (List SmtTerm × SmtTerm × SmtTerm) :=
  ts.flatMap fun a => match appOf a with
    | none => []
    | some (_, c) => if decide (a = k.sel c) then
        Us.flatMap fun b => match S.find? (·.name == b.f) with
          | none => []
          | some s => if decide (smtHead c = ClassShape.head D s) && b.reads.isEmpty && builtShape D S b s then
              let n := norm c
              ((J.filter fun p => decide (smtHead p.2 = smtHead c) && decide (norm p.2 = n)).map Prod.fst).eraseDups.flatMap
                fun g => match builtClause D S b s g c [] with
                  | none => []
                  | some _ =>
                    ((leaves (substSmt (bindParams (ptys D (b.zs ++ s.params)) (smtArgs c))
                      (tr D S (b.zs ++ s.params) b.body))).filter fun l =>
                        l.1.all fun p => !decide (decided p.1 = .Boolean !p.2)).flatMap fun l =>
                      let tests := guardTests g ++ l.1.filterMap condTest
                      if tests.all fun t => decide (__smtx_typeof t = .Bool) then
                        ((I (k.sel l.2)).filter fun i => decide (i.2.2 = k.sel l.2)).map fun i => (tests ++ i.1, i.2.1, a)
                      else []
            else []
      else []

end Check

theorem eval_decided (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) (c : SmtTerm) :
    __smtx_model_eval M (decided c) = __smtx_model_eval M c := by
  unfold decided
  split
  · exact eval_testerR hty hw _ _ _ _
  · rfl

/-- The condition of a test that holds has its value. -/
theorem condTest_true (hty : LogosTyping) {M : SmtModel} (hw : model_wf M) {p : SmtTerm × Bool}
    (h : ∀ t, condTest p = some t → __smtx_model_eval M t = .Boolean true) :
    __smtx_model_eval M p.1 = .Boolean p.2 := by
  obtain ⟨c, b⟩ := p
  unfold condTest at h
  split at h
  · next e => rw [← eval_decided hty hw, e]; simp only [__smtx_model_eval]
  · have h := h _ rfl
    cases b with
    | true => simpa using h
    | false =>
      simp only [Bool.false_eq_true, ite_false, __smtx_model_eval] at h
      generalize __smtx_model_eval M c = v at h ⊢
      cases v <;> simp_all [__smtx_model_eval_not, native_not]

/-- A term has the value of the term in a branch whose conditions hold. -/
theorem leaves_eval {M : SmtModel} : ∀ (t : SmtTerm), ∀ l ∈ leaves t,
    (∀ p ∈ l.1, __smtx_model_eval M p.1 = .Boolean p.2) → __smtx_model_eval M t = __smtx_model_eval M l.2 := by
  intro t
  fun_induction leaves t with
  | case1 c a b iha ihb =>
    intro l hl h
    rcases List.mem_append.mp hl with hl | hl
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      have hc := h (c, true) (.head _)
      rw [← iha l hl' fun p hp => h p (.tail _ hp)]
      simp only [__smtx_model_eval, hc, __smtx_model_eval_ite]
    · obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      have hc := h (c, false) (.head _)
      rw [← ihb l hl' fun p hp => h p (.tail _ hp)]
      simp only [__smtx_model_eval, hc, __smtx_model_eval_ite]
  | case2 t _ =>
    intro l hl _
    obtain rfl := List.mem_singleton.mp hl
    rfl

section Sound
variable [FunTyping] [FunCodes] {G : Graph} {O : Oracle} {P : Program} {D : List Data} {S : List Sig}

/-- **The functions that the graph doesn't answer have the values of their bodies.** -/
theorem plainBuilts_ok [G.Reads] (hP : ProgTy G O D S P) (hS : SigOk D S) {Us : List Sig} (hsub : ∀ s ∈ Us, s ∈ S)
    (hG : ∀ s ∈ Us, G s.name = none) : ∀ b ∈ plainBuilts P Us, BuiltOk G O P D S b := by
  intro b hb s hs hsn vs n v hvs hc
  obtain ⟨s', hs', hb⟩ := List.mem_filterMap.mp hb
  cases P with
  | Program fs cs ss is eqm ft =>
  dsimp only at hb
  split at hb
  swap
  · cases hb
  next f0 tp xs ts r0 body hl =>
  split at hb
  · cases hb
  next hp =>
  cases hb
  obtain rfl : s = s' := sig_eq_of_name hS.nodup hs (hsub s' hs') hsn
  refine ⟨fun rd h => absurd h List.not_mem_nil, fun ms hms bs hbs => ?_⟩
  cases hms
  have hn : ¬ n ≤ 0 := fun h0 => by rw [fcall_zero h0] at hc; cases hc
  rcases hP.np hs (by simpa using hp) with ⟨-, ⟨ws, body', hbody, -⟩ | ⟨g, hg, -⟩ | hfl⟩ | ha
  · have hl' := hbody.2
    simp only [hl] at hl'
    cases hl'
    rw [fcall_bodyW hbody hn] at hc
    simp only [List.nil_append] at hbs
    rw [hbs] at hc
    exact ⟨_, v, hc, rfl⟩
  · rw [hG s hs'] at hg; cases hg
  · exact absurd hc (hfl.no_call _ _ _ _)
  · exact absurd hc (ha.no_call _ _ _ _)

/-- **The items `bodyItems` hold where their tests do.** -/
theorem bodyItems_ok [G.Reads] (hO : O.Sound) (hty : LogosTyping) (hS : SigOk D S) (hP : ProgTy G O D S P) {M : SmtModel}
    (hw : model_wf M) (hC : ∀ m, CallsOk G O P D S m M) {norm : SmtTerm → SmtTerm}
    (hnorm : ∀ c, Called G O P D S M (norm c) ↔ Called G O P D S M c) {J : List (SmtTerm × SmtTerm)}
    (hJ : Inv G O P D S M J) {Us : List BuiltSig} (hU : ∀ b ∈ Us, BuiltOk G O P D S b) {q : ClassSig} {k : ClassShape}
    {ts : List SmtTerm} {I : SmtTerm → List (List SmtTerm × SmtTerm × SmtTerm)}
    (hI : ∀ t, ∀ i ∈ I t, TestedOk G O P D q M i) :
    ∀ i ∈ bodyItems D S norm J Us k ts I, TestedOk G O P D q M i := by
  intro it hit
  obtain ⟨a, -, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  · cases hit
  next _ c _ =>
  split at hit
  swap
  · cases hit
  next ha =>
  obtain rfl := of_decide_eq_true ha
  obtain ⟨b, hb, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  · cases hit
  next s hs =>
  split at hit
  swap
  · cases hit
  next hsh =>
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hsh
  obtain ⟨⟨hhd, hrd⟩, hsh⟩ := hsh
  dsimp only at hit
  obtain ⟨g, hg, hit⟩ := List.mem_flatMap.mp hit
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hg)
  obtain ⟨hp, hpn⟩ := List.mem_filter.mp hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpn
  split at hit
  · cases hit
  next t0 ht0 =>
  obtain ⟨l, hl, hit⟩ := List.mem_flatMap.mp hit
  split at hit
  swap
  · cases hit
  next htests =>
  simp only [List.all_eq_true, decide_eq_true_eq] at htests
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hit
  obtain ⟨hi, hie⟩ := List.mem_filter.mp hi
  have hie := of_decide_eq_true hie
  obtain ⟨h1, h2⟩ := hI _ i hi
  refine ⟨fun t ht => (List.mem_append.mp ht).elim (fun h => eval_bool hty hw (htests t h)) (h1 t), fun ht => ?_⟩
  obtain ⟨x, w, a1, a2, a3, a4, a5, a6⟩ := h2 fun t h => ht t (List.mem_append_right _ h)
  have hgt : __smtx_model_eval M p.1 = .Boolean true := by
    by_cases h1 : p.1 = .Boolean true
    · rw [h1]; simp only [__smtx_model_eval]
    · exact ht _ (List.mem_append_left _ (List.mem_append_left _ (by simp [guardTests, h1])))
  have hcalled : Called G O P D S M c := (hnorm _).mp (hpn.2 ▸ (hnorm _).mpr (hJ p hp hgt))
  have hpar : paramsB (ptys D (b.zs ++ s.params)) (([] : List (SmtTerm × SmtTerm)).map Prod.snd ++ smtArgs c) = true := by
    unfold builtClause at ht0
    dsimp only at ht0
    split at ht0
    · next h => exact (Bool.and_eq_true_iff.mp h).1
    · cases ht0
  obtain ⟨N, bs, m, w', T, hT, hwN, hcN, hvN, hE, hev, hk, hcw⟩ := built_run hO hP hS hs hsh (hU b hb) hty hw hC hhd
    hcalled (its := []) (by rw [hrd]; exact .nil) hpar (by simp [readHyps, hrd])
  have hbv := (ev hO hty hS hP.data (call_ty' hO hty hS hP m) hk _ w' hE hev).2 N hwN (hcN m) hvN
  have hbody := (hT _ _ hk).trans hbv
  have hleaf := leaves_eval _ l (List.mem_of_mem_filter hl) fun c hc => condTest_true hty hw fun t h =>
    ht t (List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.mpr ⟨c, hc, h⟩)))
  refine ⟨x, w, a1, a2, a3, a4, a5, ?_⟩
  rw [hie] at a6
  rw [← a6]
  simp only [ClassShape.sel, __smtx_model_eval]
  rw [hcw, ← hbody, ← hleaf]
  rfl

end Sound

end Inox.Certify
