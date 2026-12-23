-- SPDX-License-Identifier: Apache-2.0
import Inox.BagInput.FitBase
import Inox.CoverageMove
import Inox.EncodesCl

/-!
# Solutions at the signature with every element

`solution_of` at `sigOf C`, the signature of the coverage with the elements of every other type past
those of the coverage, whose relation of elements is `relAt`: there the values of the input relate to
encodings that the encoder makes of them for any type of bags, such as those of the bags that closures
hold. `sigOfCheck` is what this takes of the coverage past `coverCheck`: it has no predicates and, for
now, no functions at type arguments, its kinds are of its elements (`belowCheck`), and so are the
elements of the scopes of its functions (`scopesBelow`) and the types of elements of the quantifiers
over functions.
-/

namespace Inox.BagInput

open Inox.Semantics Inox.Bags Inox.Typing Inox.Encoded Inox.Input Inox.Joined

/-- The relation of the elements of bags at `sigOf C`. -/
noncomputable def relAt (O : Oracle) (C : Coverage) (R0 Re : InputRead) : Nat → Value → Value → Prop :=
  elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C)

/-- The functions of the coverage are at elements of the coverage, and so are the types of elements of
their bodies. -/
def scopesBelow (C : Coverage) : Bool :=
  C.scopes.all fun (_, is, c) => is.all (· < top C) && c.types.all (·.1 < top C)

/-- The functions that the coverage reads at no elements have no type parameters, and it has no others that
have values where their encodings do. -/
def plainFuns (C : Coverage) : Bool :=
  C.sig.funs.all fun e => !e.2.1.isEmpty || ((C.defs.lookup e.1).all (·.1.isEmpty) &&
    (C.sig.sig.total e.1 [] || C.sig.totalAt.all (·.1 != e.1)))

theorem plainFuns_sound {C : Coverage} (h : plainFuns C = true) {f : Id} {ks : List Kind} {k : Kind}
    (hf : C.sig.sig.funs f [] = some (ks, k)) :
    (∀ d, C.defs.lookup f = some d → d.1 = []) ∧
      ∀ tps, (sigOf C).totalAt f tps = C.sig.sig.total f [] := by
  have hf := List.all_eq_true.1 h _ (entryAt_mem hf)
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    List.all_eq_true, bne_iff_ne] at hf
  refine ⟨fun d hd => by simpa [hd] using hf.1, fun tps => ?_⟩
  rcases hf.2 with ht | ht
  · simp only [sigOf, ht, Bool.true_or]
  · have : C.sig.sig.totalAt f tps = false := by
      simp only [CSig.sig, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
      exact fun e he hef => absurd hef (ht e he)
    simp only [sigOf, this, Bool.or_false]

/-- What `solution_at` takes of the coverage past `coverCheck`. -/
def sigOfCheck (C : Coverage) : Bool :=
  C.sig.preds.isEmpty && belowCheck C && scopesBelow C && C.sig.funsAt.isEmpty &&
    (C.sig.fns.all fun f => f.1.all fun p => decide (p.1 < top C)) && plainFuns C &&
    C.fnKinds.all fun p => match p.2 with | .fn _ (.elem i) => decide (i < top C) | _ => true

section
variable {C : Coverage}

theorem sigOfCheck_sound (h : sigOfCheck C = true) :
    C.sig.preds = [] ∧ belowCheck C = true ∧ scopesBelow C = true ∧ C.sig.funsAt = [] ∧
      (∀ L k t t', (L, k, t, t') ∈ C.sig.fns → ∀ p ∈ L, p.1 < top C) ∧
      ∀ t ks i, (t, .fn ks (.elem i)) ∈ C.fnKinds → i < top C := by
  unfold sigOfCheck at h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hp, hb⟩, hf⟩, ha⟩, hn⟩, -⟩, hk⟩ := h
  simp only [List.all_eq_true, decide_eq_true_eq] at hn hk
  exact ⟨hp, hb, hf, ha, fun L k t t' hm => hn _ hm, fun t ks i hm => by simpa using hk _ hm⟩

theorem sigOfCheck_plainFuns (h : sigOfCheck C = true) : plainFuns C = true := by
  simp only [sigOfCheck, Bool.and_eq_true] at h
  exact h.1.2

theorem sigOf_eq : sigOf C = C.sig.sig.withElems (sigOf C).elemKind (sigOf C).funsAt (sigOf C).totalAt
    (sigOf C).quant :=
  rfl

/-- `sigOf C` keeps the signature of the coverage. -/
theorem sigOf_extends (hfa : C.sig.funsAt = []) :
    C.sig.sig.Extends (sigOf C).elemKind (sigOf C).funsAt (sigOf C).totalAt (sigOf C).quant where
  bag i k h := by
    rcases h with h | h
    · exact .inl h
    · by_cases hi : i < top C
      · exact .inr (by rw [h]; exact (sigOf_elemKind_lt hi).symm)
      · exact .inl (by rw [h, sig_elemKind_ge hi])
  quant i h := by
    have hi : i < top C := by
      by_contra hi
      rw [sig_quant_ge hi] at h
      cases h
    exact sigOf_elemKind_lt hi
  quantQ i h := by
    have hi : i < top C := by
      by_contra hi
      rw [sig_quant_ge hi] at h
      cases h
    rw [sigOf_quant_lt hi, h]
  funsAt f tps x h := by simp [CSig.sig, hfa, entryOf] at h
  totalAt f tps h := by simp only [sigOf, h, Bool.or_true]

theorem sigOf_grows (hfa : C.sig.funsAt = []) : C.sig.sig.Grows (sigOf C) :=
  ⟨_, _, _, _, _, _, _, rfl, sigOf_extends hfa⟩

/-- The functions of the coverage at the elements of `sigOf C`, where their scopes are below `top C`
(`scopesBelow`) and the coverage has no functions at type arguments. -/
theorem funsDefs_elemsAt {O : Oracle} {Ps P : Program} (hsb : scopesBelow C = true)
    (hfa : C.sig.funsAt = []) (hF : C.FunsDefs O Ps P (elemTy C.elems)) :
    C.FunsDefs O Ps P (elemsAt C) := by
  refine ⟨fun f is ks k tparams params body body' c hl hd hc => ?_,
    fun f tps _ _ _ _ _ _ _ hl _ => by simp [CSig.sig, hfa, entryOf] at hl⟩
  have hb := List.all_eq_true.1 hsb _ (entryAt_mem hc)
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  obtain ⟨hbi, hbt⟩ := hb
  have hm : is.map (elemsAt C) = is.map (elemTy C.elems) :=
    List.map_congr_left fun i hi => elemsAt_lt (hbi i hi)
  obtain ⟨h1, h2, h3⟩ := hF.1 f is ks k tparams params body body' c hl hd hc
  refine ⟨h1, h2, fun tys tps hr i T hiT => ?_⟩
  rw [elemsAt_lt (hbt _ hiT)]
  exact h3 tys tps (hm ▸ hr) i T hiT

/-- What `Funs` assumes of the uninterpreted functions at `sigOf C`, for any sound oracle: both
programs interpret them, the interpretation of the encoded program `P` encodes that of `Ps`, and
the types of elements of the encoding resolve to those of `T0`. -/
def UnintsAt (C : Coverage) (Ps P : Program) (T0 : Nat → Ty) : Prop :=
  ∀ f is ks k, (sigOf C).unint f is = some (ks, k) →
    ∃ Tu params body body', InterpIn f (is.map T0) params body Ps ∧
      InterpIn f (is.map fun i => encTy C.names (T0 i)) params body' P ∧
      Encodes C.names (sigOf C) Tu ((sigOf C).total f is) (fun x => (params.zip ks).lookup x)
        body body' k ((sigOf C).flat f is) ∧
      ∀ (O : Oracle), O.Sound → ∀ i T, Tu i T → O.resolve [] T = T0 i

/-- `UnintsAt` where the coverage has no uninterpreted functions. -/
theorem unintsAt_nil (hu : C.sig.unint = []) {Ps P : Program} {T0 : Nat → Ty} : UnintsAt C Ps P T0 :=
  fun f is _ _ h => by simp [sigOf, CSig.sig, hu, entryAt] at h

/-- The functions of `sigOf C`, from the functions of the coverage (`Coverage.FunsDefs`) and its
uninterpreted functions at `sigOf C` (`UnintsAt`), where it has no functions at type arguments. -/
theorem funs_sigOf {O : Oracle} (hO : O.Sound) (hok : C.Ok) (hfa : C.sig.funsAt = [])
    (hpf : plainFuns C = true) {Ps P : Program}
    {T0 : Nat → Ty} (hFs : C.FunsDefs O Ps P T0) (hU : UnintsAt C Ps P T0) :
    Funs O Ps P C.names T0 (sigOf C) := by
  obtain ⟨h1, h3, h4⟩ := Coverage.funs_parts hok hFs
  have hX := sigOf_extends (C := C) hfa
  refine ⟨fun f is ks k h => ?_, fun f is ks k h => ?_, fun f tps ks k h => ?_, h4⟩
  · obtain ⟨Tf, tparams, params, body, body', i1, i2, he, hr⟩ := h1 f is ks k h
    exact ⟨Tf, tparams, params, body, body', i1, i2, he.move hX, hr⟩
  · obtain ⟨Tu, params, body, body', i1, i2, he, hr⟩ := hU f is ks k h
    exact ⟨Tu, params, body, body', i1, i2, he, hr O hO⟩
  · have h : C.sig.sig.funs f [] = some (ks, k) := by
      cases hf : C.sig.sig.funs f [] with
      | none => simp [sigOf, hf, show C.sig.sig.funsAt f tps = none by simp [CSig.sig, hfa, entryOf]] at h
      | some x => simpa [sigOf, hf] using h
    obtain ⟨htp, hta⟩ := plainFuns_sound hpf h
    have hD := hok.2.1
    simp only [defsCheck, bodiesCheck, Bool.and_eq_true] at hD
    have hall := List.all_eq_true.1 hD.1.1 _ (entryAt_mem h)
    dsimp only at hall
    split at hall
    · next tparams params body body' c hd hc =>
      obtain ⟨i1, i2, hr⟩ := hFs.1 f [] ks k _ _ _ _ c h hd hc
      obtain rfl : tparams = [] := htp _ hd
      refine ⟨TeOf c.types, [], params, body, body', i1, i2, ?_, fun tys i T hT => ?_⟩
      · rw [hta]
        exact (Encodes.move hX (encodesCheck_sound hall)).unflat
      · have h0 : ∀ tps, bind_types [] tps tys = [] := fun tps => by cases tps <;> simp [bind_types]
        rw [h0, ← h0 []]
        exact hr tys [] (by rw [hO.resolve_all, List.map_nil]) i T hT
    · cases hall

/-- The elements of the coverage are among those below `top C`. -/
theorem elems_lt (hel : elemsOk C = true) : ∀ i T, (i, T) ∈ C.elems → i < top C := by
  intro i T hm
  simp only [elemsOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hel
  exact (hel.1 _ hm).1

/-- `TysAt` at the types of the elements of `sigOf C`. -/
theorem tysAt_elemsAt {O : Oracle} {Te : Types} (hlt : ∀ p ∈ Te, p.1 < top C)
    {tys tys' : List TypeBinding} (hT : TysAt O C.names (TeOf Te) (elemTy C.elems) tys tys') :
    TysAt O C.names (TeOf Te) (elemsAt C) tys tys' :=
  ⟨fun i T h => by rw [elemsAt_lt (hlt _ h)]; exact hT.1 i T h,
    fun i T h => by rw [elemsAt_lt (hlt _ h)]; exact hT.2.1 i T h, hT.2.2⟩

end

section
variable {O : Oracle}

/-- What `coverCheck` and `sigOfCheck` give at `sigOf C`: the functions of the coverage at the elements
`elemsAt C`, `Base`, and the typing at the types of elements that quantifiers may range over
(`ElemsFixed`). -/
theorem coverCheck_sigOf_fixed (hO : O.Sound) (hTW : O.Answered) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) :
    C.FunsDefs O R0.program Re.program (elemsAt C) ∧
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C))
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      L.inv L.bi L.eq L.b1 L.b2 ∧
    ElemsFixed O C Re := by
  obtain ⟨hp, hbl, hsb, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨hFs0, -, -⟩ := coverCheck_base hO hTW hok h hi
  have e : C.sig.noPreds = C.sig := by unfold CSig.noPreds; rw [← hp]
  have hpl : C.plain = C := by simp only [Coverage.plain, e]
  have h0 := h
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hsig⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h0
  rw [hpl] at hsig
  have hFs := funsDefs_elemsAt hsb hfa hFs0
  exact ⟨hFs, coverCheck_base_sigOf hO hTW hok h hp hbl hFs (hpl ▸ hi)⟩

/-- What `coverCheck` and `sigOfCheck` give at `sigOf C`: the functions of the coverage at the elements
`elemsAt C`, and `Base`. -/
theorem coverCheck_sigOf (hO : O.Sound) (hTW : O.Answered) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) :
    C.FunsDefs O R0.program Re.program (elemsAt C) ∧
    Base O R0.program Re.program C.names
      (elems O R0.program Re.program C.names (elemsAt C) (sigOf C) (κOf C))
      (fun _ => veq O R0.program) (elemsAt C) (sigOf C)
      L.inv L.bi L.eq L.b1 L.b2 :=
  let ⟨h1, h2, _⟩ := coverCheck_sigOf_fixed hO hTW hok h hi hc
  ⟨h1, h2⟩

/-- A solution of the input with bags gives one of the encoded input, where the checks hold and the
functions that quantifiers range over correspond at `sigOf C` (`OneWay`). -/
theorem solution_at (hO : O.Sound) (hTW : O.Answered) {L : BagLink} {C : Coverage} (hok : C.Ok)
    {R0 Re : InputRead} (h : coverCheck L C R0 Re = true) (hi : Interprets Re.interps (mergeInterps C.plain.sig Re))
    (hc : sigOfCheck C = true) (hU : UnintsAt C R0.program Re.program (elemsAt C))
    (hW : OneWay O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
      (elemsAt C) (sigOf C))
    (hV : VarsFwd O R0.program Re.program C.names (relAt O C R0 Re) (fun _ => veq O R0.program)
      (elemsAt C) (sigOf C) C.varFns)
    {vs : List Value} (hs : Solves O R0 vs) : ∃ vs', InputSolution O Re vs' := by
  obtain ⟨hp, -, -, hfa, -, -⟩ := sigOfCheck_sound hc
  obtain ⟨-, hT, -⟩ := coverCheck_base hO hTW hok h hi
  obtain ⟨hFs, hB⟩ := coverCheck_sigOf hO hTW hok h hi hc
  have e : C.sig.noPreds = C.sig := by unfold CSig.noPreds; rw [← hp]
  have hpl : C.plain = C := by simp only [Coverage.plain, e]
  have h0 := h
  have hsk := coverCheck_skips h
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h0
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hel⟩, -⟩, hcs⟩, -⟩, -⟩, -⟩, hftE⟩, -⟩, hvars⟩, hqs⟩ := h0
  rw [hpl] at hel
  have hC := (Coverage.funs_parts hok hFs).2.2
  have hF := funs_sigOf hO hok hfa (sigOfCheck_plainFuns hc) hFs hU
  have hX := sigOf_extends hfa
  have hT' := tysAt_elemsAt (fun p hp => elems_lt hel p.1 p.2 hp) hT
  obtain ⟨hty, bs, hbind, hq⟩ := hs
  have htyOfE : Re.vars.map (fun p => Re.tyOf p.1 p.2) = Re.vars.map Prod.snd := by
    simp [InputRead.tyOf, hftE]
  obtain ⟨ws, ws', vs', bs', hE, hw, hbw, hbind', hrel, htys⟩ := vars_enc hX hB (sigOk_sound hok.1) hC
    hT' hW hV hcs _ _ _ vs bs hvars hbind hty
  have henc := Coverage.encoded_at hok hX hB hF hW hsk.1 hsk.2 (env := .Env [] ws') (env' := .Env [] bs') hT' hrel
    (fun p hp => let ⟨n, hn⟩ := hq p.1 (queries_fst _ _ _ hqs p hp); ⟨n, truth_evs hbind hbw hE hw hn⟩)
  refine ⟨vs', ?_, bs', hbind', ?_⟩
  · rw [htyOfE, bindsOf_eq hbind']
    exact htys _
  · intro q hq'
    obtain ⟨p, hp, rfl⟩ := queries_snd _ _ _ hqs q hq'
    exact henc p hp

end

end Inox.BagInput
