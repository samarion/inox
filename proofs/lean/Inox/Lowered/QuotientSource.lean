/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.QuotientReps
import Inox.Lowered.LowersBoth
import Inox.Quotient.Contract

/-!
# How the graphs read and construct the values of quotients

The input reads the representation of a value of a quotient by functions that its graph answers
with that of the chosen member of the class (`Inox.Quotient.readChosen`), which the lowered program
reads by the field of the lowered value (`read_chosen`). The lowered program constructs a value of a
quotient by a function that its graph answers with the lowering of its class (`absBy`), which is that
of all values whose representations are lowered to the argument (`abs_chosen`), since the equivalence
holds of representations that the input finds equal. So the lowering reads an input with quotients as
it needs to where the solver's assumption of the quotients holds (`source_of_assumption`).
-/

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim)
open Inox.Quotient (Ev Veq Shape HasS Laws least readRep readChosen QuotientAssumption)

open Classical in
/-- The function that constructs the values of the quotient of the constructor `c` at `tps`, with a
representation of the kind `k`, on the graph of the lowered program: the lowering of the values that
the input constructs of what is lowered to the argument. -/
noncomputable def absBy (T : Id → List Ty → Option (Id × List LK)) (Cd : Vals)
    (K : Id → List Ty → Option Id) (C : Codes) (CT : DCodes) (c : Id) (tps : List Ty) (s : Id)
    (k : LK) : List Value → Result Value
  | [x'] => if h : ∃ w', ∀ x, Has T Cd k x → Cd.data (.ADTV c tps [x]) → VK K C k x x' CT →
      VK K C (.data s) (.ADTV c tps [x]) w' CT then .Ok h.choose else .Stuck
  | _ => .Stuck

section
variable {O : Oracle} {Ps P : Program} {T : Id → List Ty → Option (Id × List LK)} {Cd : Vals}
  {K : Id → List Ty → Option Id} {C : Codes} {CT : DCodes} {E : Id → Bool} {D : Id → List Ty}
  {σ : Id → Id} {F : Id → List Ty → Option (List Shape)} {Rep : Id → List Ty → Value → Prop}

theorem eqKind_plain {k : LK} (h : eqKind E k = true) : k.plain = true := by
  cases k <;> simp_all [eqKind, LK.plain]

theorem eqKind_eqK {k : LK} (h : eqKind E k = true) : eqK E k = true := by
  cases k <;> simp_all [eqKind, eqK]

/-- The values of a kind whose equality is kept, which have no function values, are lowered at the
kind as at any other. -/
theorem vk_eqKind (hE : EqOk T E D) {k : LK} {v v' : Value} (hk : eqKind E k = true)
    (h : Has T Cd k v) : VK K C k v v' CT ↔ VR K C v v' :=
  ⟨vr_of_vk (eqKind_plain hk), fun hr => vk_of_vr_df (eqKind_plain hk) hr
    (.inr (.noClo (has_no_closure hE h (eqKind_eqK hk))))⟩

/-- A kind of fields whose equality is kept is one of elements whose equality is kept. -/
theorem eqKind_ek {k : LK} (hk : eqKind E k = true) : ∃ e : EK, e.lk = k ∧ e.ok E = true ∧
    ∀ {v v' : Value}, Has T Cd k v → (VH T Cd K C e v v' ↔ VR K C v v') := by
  have hp : ∀ p : PK, ∀ {v v' : Value}, Has T Cd (EK.prim p).lk v →
      (VH T Cd K C (.prim p) v v' ↔ VR K C v v') := fun p v v' h => by
    have hv := has_pk h (ek_pk p)
    refine ⟨fun h2 => ?_, fun h2 => ⟨h, hv, vr_prim h2 (ofV_prim hv)⟩⟩
    obtain ⟨-, -, rfl⟩ := h2
    exact .prim (ofV_prim hv)
  cases k with
  | int => exact ⟨.prim .int, rfl, rfl, @hp .int⟩
  | bool => exact ⟨.prim .bool, rfl, rfl, @hp .bool⟩
  | real => exact ⟨.prim .real, rfl, rfl, @hp .real⟩
  | str => exact ⟨.prim .str, rfl, rfl, @hp .str⟩
  | bv s w => exact ⟨.prim (.bv s w), rfl, rfl, @hp (.bv s w)⟩
  | data s => exact ⟨.data s, rfl, hk, fun h => ⟨fun h2 => h2.2, fun h2 => ⟨h, h2⟩⟩⟩
  | _ => simp [eqKind] at hk

/-- The representatives of the values of a kind whose equality is kept have lowerings. -/
theorem lowering_ex_aux (hE : EqOk T E D)
    (hK : ∀ c tps s ks, T c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    {k : LK} {v : Value} (h : Has T Cd k v) :
    (eqKind E k = true → ∃ v', VR K C.flat v v') ∧
      ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (eqKind E) = true →
        ∃ vs', VRs K C.flat vs vs' := by
  induction h with
  | int | bool | real | str | bv => exact ⟨fun _ => ⟨_, .prim rfl⟩, fun _ _ h => by cases h⟩
  | tupleNil =>
    refine ⟨fun h => by simp [eqKind] at h, fun ks vs h1 h2 _ => ?_⟩
    cases h1; cases h2
    exact ⟨_, .nil⟩
  | tupleCons _ _ ih ihr =>
    refine ⟨fun h => by simp [eqKind] at h, fun ks vs h1 h2 hk => ?_⟩
    cases h1; cases h2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    obtain ⟨v', h1⟩ := ih.1 hk.1
    obtain ⟨vs', h2⟩ := ihr.2 _ _ rfl rfl hk.2
    exact ⟨_, .cons h1 h2⟩
  | @data s c tps ks vs hc h hd ih =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    obtain ⟨c', hc'⟩ := hK _ _ _ _ hc hk
    obtain ⟨vs', h1⟩ := ih.2 _ _ rfl rfl (hE _ _ _ _ hc hk).1
    exact ⟨.ADTV c' [] vs', .adt hc' h1⟩
  | _ => exact ⟨fun h => by simp [eqKind] at h, fun _ _ h => by cases h⟩

/-- A value of a datatype whose equality is kept has a lowering. -/
theorem lowering_ex (hE : EqOk T E D)
    (hK : ∀ c tps s ks, T c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hR : RepsOk O Ps T Cd E C.rep) {s : Id} {v : Value} (hs : E s = true)
    (h : Has T Cd (.data s) v) : ∃ v', VR K C v v' := by
  obtain ⟨w, hw⟩ := hR.ex hs h
  have := has_repV hE (fun _ _ _ _ _ => hR.has) hw (k := .data s) hs h
  obtain ⟨v', hv⟩ := (lowering_ex_aux (C := C) hE hK this).1 hs
  exact ⟨v', vr_unfactor hw hv⟩

/-- The representation in a value of the kind of a quotient is one of the quotient. -/
theorem RepKinds.rep (hS : RepKinds O Ps T Cd E D σ F Rep) (hQ : QuotKinds Ps T E D σ) {c s f : Id}
    {tps : List Ty} {ks : List LK} {x : Value} (hf : sort_equality Ps c = some f)
    (hc : T c tps = some (s, ks)) (hs : E s = true) (h : Has T Cd (.data s) (.ADTV c tps [x])) :
    Rep f tps x := by
  have h := hS.shape hs h
  rw [(hQ.eqOk _ _ _ _ hc hs).2] at h
  cases h with
  | adt _ h1 => rw [hf] at h1; cases h1
  | quot _ h1 h2 => rw [hf] at h1; cases h1; exact h2

open Classical in
/-- The graph of the lowered program answers the function that constructs the values of a quotient
as the input constructs them (`Source.abs`), where the equivalence of the quotient holds of
representations that the input finds equal. -/
theorem abs_chosen (hO : O.Sound) (hQ : QuotKinds Ps T E D σ)
    (hS : RepKinds O Ps T Cd E D σ F Rep)
    (hK : ∀ c tps s ks, T c tps = some (s, ks) → E s = true → ∃ c', K c tps = some c')
    (hR : RepsOk O Ps T Cd E C.rep) (hq : KeepsEq O Ps P T Cd K C E)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      Veq O Ps x y true → ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true))
    {c s f : Id} {tps : List Ty} {k : LK} (hf : sort_equality Ps c = some f)
    (hc : T c tps = some (s, [k])) (hs : E s = true) {x x' : Value} (hx : Has T Cd k x)
    (hd : Cd.data (.ADTV c tps [x])) (h : VK K C k x x' CT) :
    ∃ w', absBy T Cd K C CT c tps s k [x'] = .Ok w' ∧ VK K C (.data s) (.ADTV c tps [x]) w' CT := by
  have hE := hQ.eqOk
  have hk : eqKind E k = true := by simpa using (hE _ _ _ _ hc hs).1
  have hdat : ∀ {y : Value}, Has T Cd k y → Cd.data (.ADTV c tps [y]) →
      Has T Cd (.data s) (.ADTV c tps [y]) := fun h h' => .data hc (.tupleCons h .tupleNil) h'
  obtain ⟨e, rfl, hok, he⟩ := eqKind_ek (T := T) (Cd := Cd) (K := K) (C := C) hk
  have h0 : ∃ w', ∀ y, Has T Cd e.lk y → Cd.data (.ADTV c tps [y]) → VK K C e.lk y x' CT →
      VK K C (.data s) (.ADTV c tps [y]) w' CT := by
    obtain ⟨w', hw⟩ := lowering_ex hE hK hR hs (hdat hx hd)
    refine ⟨w', fun y hy hdy hyx => (vk_eqKind hE (k := .data s) hs (hdat hy hdy)).2 ?_⟩
    have vx := (he hx).2 ((vk_eqKind hE hk hx).1 h)
    have vy := (he hy).2 ((vk_eqKind hE hk hy).1 hyx)
    have e1 := (hq.low hok vx vx 0).symm.trans (hq.low hok vx vy 0)
    simp only [decide_true, Result.Ok.injEq] at e1
    have hxy : Veq O Ps y x true := by
      have := hq.cmp hok hy hx
      rwa [decide_eq_true (of_decide_eq_true e1.symm).symm] at this
    have hxy' : Veq O Ps (.ADTV c tps [y]) (.ADTV c tps [x]) true :=
      (Inox.Quotient.veq_quot_true hO hf).2 (hcongr _ _ _ _ _ hf
        (hS.rep hQ hf hc hs (hdat hy hdy)) (hS.rep hQ hf hc hs (hdat hx hd)) hxy)
    have hn := Inox.Quotient.veq_unique (hq.cmp (e := .data s) hs (hdat hy hdy) (hdat hx hd)) hxy'
    exact (hq.close (e := .data s) hs (hdat hy hdy) (of_decide_eq_true hn) ⟨hdat hx hd, hw⟩).2
  exact ⟨_, by rw [absBy, dite_eq_left h0], h0.choose_spec x hx hd h⟩

theorem select_one {ps : List Param} {f : Id} {v : Value} (h : fieldNames ps = [f]) :
    select_field ps [v] f = .Ok v := by
  match ps, h with
  | [.Param g B], hn =>
    simp only [fieldNames, List.cons.injEq, and_true] at hn
    subst hn
    simp [select_field]
  | .Param _ _ :: .Param _ _ :: _, hn => simp [fieldNames] at hn

/-- The graph of the input answers the function that reads the field `sel` of the values of a
quotient as the lowered program reads the field `f'` of their lowerings (`Source.read`). -/
theorem read_chosen (hO : O.Sound) (hQ : QuotKinds Ps T E D σ) (hS : RepKinds O Ps T Cd E D σ F Rep)
    (hL : Laws O Ps Rep) (hrep : C.rep = chosenRep O Ps F Rep) {s sel f' : Id} {k : LK}
    (hs : E s = true) (hf : ∀ c tps ks, T c tps = some (s, ks) → ks = [k] ∧
      (∃ f ps, sort_equality Ps c = some f ∧ CtorIn c ps Ps ∧ fieldNames ps = [sel]) ∧
      ∀ c', K c tps = some c' → ∃ ps, CtorIn c' ps P ∧ fieldNames ps = [f'])
    {v v' : Value} (hv : Has T Cd (.data s) v) (h : VK K C (.data s) v v' CT) :
    ∃ r r', readChosen Ps (least O Ps F Rep) sel [v] = .Ok r ∧ Has T Cd k r ∧ VK K C k r r' CT ∧
      selectOf P v' f' = .Ok r' := by
  have hE := hQ.eqOk
  have hr := (vk_eqKind hE (k := .data s) hs hv).1 h
  have hH := hv
  cases hv with
  | @data s c tps ks vs hc hvs _ =>
  obtain ⟨rfl, ⟨f, qs, hq, hin, hns⟩, hsel⟩ := hf _ _ _ hc
  have hk : eqKind E k = true := by simpa using (hE _ _ _ _ hc hs).1
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (has_tuple_length hvs)
  obtain ⟨r, e1, e2, e3, -⟩ := chosen_spec hO hQ hS hL hs hq hH
  have hread : ∀ z, readRep Ps sel (.ADTV c tps [z]) = .Ok z := by
    intro z
    cases Ps with
    | Program fns cs ss is eqm ft =>
    obtain ⟨s', hl⟩ := hin
    simp only [readRep, hq, hl]
    exact select_one hns
  cases hr with
  | prim h0 => simp [IsPrim] at h0
  | @adt _ c' _ tps' _ vs' hc' hvs =>
  obtain ⟨ps, hp, hn⟩ := hsel _ hc'
  rw [hrep, e2] at hvs
  cases e3 with
  | data hc2 h1 _ =>
  rw [hc] at hc2; cases hc2
  cases h1 with
  | tupleCons h1 _ =>
  cases hvs with
  | @cons _ r' _ _ hr hrs =>
  cases hrs
  refine ⟨r, r', by simp only [readChosen, hread, e1], h1, (vk_eqKind hE hk h1).2 hr, ?_⟩
  cases P with
  | Program fns cs ss is eqm ft =>
  obtain ⟨s', hl⟩ := hp
  simp only [selectOf, hl]
  exact select_one hn

/-- What the input constructs on the graph `Gs`, of values of the kinds `T` of the fields, is of the
values that `Cd` doesn't tell from others by their kinds (`Source.good`). -/
def ConstructsOk (Gs : Graph) (O : Oracle) (Ps : Program) (T : Id → List Ty → Option (Id × List LK))
    (Cd : Vals) : Prop :=
  ∀ {A : Asm} {fuel : Int} {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {w : Value} {s : Id}
    {ks : List LK}, A.Le (asmC Gs O Ps) → fconstructA A Gs O Ps fuel env c tps vs = .Ok w →
      T c (erase_all (O.resolve_all (env_types env) tps)) = some (s, ks) →
        Has T Cd (.tuple ks) (.TupleV vs) → Cd.data w

/-- The signature `S` reads and constructs the quotients of `Ps` by functions that the graphs `Gs`
and `G` answer with the members `ch` of the classes and their lowerings by `C`: the graph `Gs` answers
no functions that are inlined nor invariants, and `G` answers what the others are lowered to alike
(`ans`). The constructors of the sorts with equivalences of their own are those of `S.quots`, and
those of the kinds whose equality is kept are lowered. -/
structure QuotSig (Gs G : Graph) (Ps P : Program) (S : LSig) (C : Codes) (Cd : Vals)
    (CT : DCodes) (ch : Value → Value) : Prop where
  inl : ∀ f ps b, S.inl f = some (ps, b) → Gs f = none
  inv : ∀ c x, S.invs c = some x → ∀ fns cs ss is eqm ft c0 s fs s0 tps i eq,
    Ps = .Program fns cs ss is eqm ft → lookup_ctor cs c = .Ok (.Constructor c0 s fs) →
      lookup_sort ss s = .Ok (.Sort s0 tps (some i) eq) → Gs i = none
  ans : ∀ f o g ks k hs, S.funs f o = some (g, ks, k) → Gs f = some hs →
    ∃ gg, G g = some gg ∧ ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      VKs S.ctors C ks vs vs' CT →
        (∀ v, hs vs = .Ok v → Has S.kinds Cd k v ∧ ∃ v', VK S.ctors C k v v' CT ∧ gg vs' = .Ok v') ∧
        (hs vs = .Stuck → gg vs' = .Stuck)
  quots : ∀ c, S.quots c = false → sort_equality Ps c = none
  ctors : ∀ c tps s ks, S.kinds c tps = some (s, ks) → S.eqSorts s = true →
    ∃ c', S.ctors c tps = some c'
  abs : ∀ c tps g s k, S.absf c tps = some (g, s, k) → (∃ f, sort_equality Ps c = some f) ∧
    S.eqSorts s = true ∧ S.kinds c tps = some (s, [k]) ∧
      G g = some (absBy S.kinds Cd S.ctors C CT c tps s k)
  read : ∀ f s f' k, S.reads f s = some (f', k) → ∃ sel, Gs f = some (readChosen Ps ch sel) ∧
    S.eqSorts s = true ∧ ∀ c tps ks, S.kinds c tps = some (s, ks) → ks = [k] ∧
      (∃ f ps, sort_equality Ps c = some f ∧ CtorIn c ps Ps ∧ fieldNames ps = [sel]) ∧
      ∀ c', S.ctors c tps = some c' → ∃ ps, CtorIn c' ps P ∧ fieldNames ps = [f']
  repD : CT.plain = false → CT.rep = C.rep

/-- A program with quotients is read as the lowering needs it, with the least members of the classes
as their representatives, where the equivalences of the quotients are equivalences of their
representations (`hL`), and hold of those that the input finds equal (`hcongr`). -/
theorem source_chosen {Gs G : Graph} {S : LSig} {code : Int → Option (Value → Prop)}
    (hO : O.Sound) (hC : Ctors Ps P S) (hQ : QuotKinds Ps S.kinds S.eqSorts S.dtargs σ)
    (hK : RepKinds O Ps S.kinds Cd S.eqSorts S.dtargs σ F Rep)
    (hCd : ConstructsOk Gs O Ps S.kinds Cd) (hL : Laws O Ps Rep)
    (hcongr : ∀ c f tps x y, sort_equality Ps c = some f → Rep f tps x → Rep f tps y →
      Veq O Ps x y true → ∃ n, call O Ps false n f tps [] [x, y] = .Ok (.BoolV true))
    (hS : QuotSig Gs G Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT (least O Ps F Rep)) :
    Source Gs G O Ps P S (repCodes code (chosenRep O Ps F Rep)) Cd CT := by
  have hR := repsOk_chosen (P := P) hO hQ hK hL hcongr hC.noEq
  have hE := keepsEq_reps (code := code) hO hC.ctorInj hC.eqOk hC.noEq hR
  refine ⟨hS.inl, hS.inv, hS.ans, hE, vh_no_closure hC.eqOk, hCd, fun c h tps vs => chosenRep_own (hS.quots c h) tps vs, hS.repD,
    fun c tps g s k h => ?_, fun f s f' k h => ?_⟩
  · obtain ⟨⟨f, hf⟩, hs, hc, hg⟩ := hS.abs c tps g s k h
    exact ⟨hS.ctors _ _ _ _ hc hs, hc, _, hg, fun x x' hx hd hv =>
      abs_chosen hO hQ hK hS.ctors hR hE hcongr hf hc hs hx hd hv⟩
  · obtain ⟨sel, hg, hs, hf⟩ := hS.read f s f' k h
    exact ⟨_, hg, fun v v' hv h => read_chosen hO hQ hK hL rfl hs hf hv h⟩

/-- `source_chosen` of what the solver assumes of a program with quotients, for the graph
(`classGraph`) that reads the chosen members of the classes and answers the functions `A`. -/
theorem source_of_assumption {G : Graph} {S : LSig} {code : Int → Option (Value → Prop)}
    {A : Id → Option (List Ty)} {vars : List (Id × Ty)} {qs : List Expr}
    (hO : O.Sound) (hC : Ctors Ps P S) (hQ : QuotKinds Ps S.kinds S.eqSorts S.dtargs σ)
    (hK : RepKinds O Ps S.kinds Cd S.eqSorts S.dtargs σ F Rep)
    (hCd : ConstructsOk (Inox.Quotient.classGraph O Ps (least O Ps F Rep) A) O Ps S.kinds Cd)
    (hA : QuotientAssumption Rep O Ps F A vars qs)
    (hS : QuotSig (Inox.Quotient.classGraph O Ps (least O Ps F Rep) A) G Ps P S
      (repCodes code (chosenRep O Ps F Rep)) Cd CT (least O Ps F Rep)) :
    Source (Inox.Quotient.classGraph O Ps (least O Ps F Rep) A) G O Ps P S
      (repCodes code (chosenRep O Ps F Rep)) Cd CT :=
  source_chosen hO hC hQ hK hCd hA.laws hA.equal hS

end

end Inox.Lowered
