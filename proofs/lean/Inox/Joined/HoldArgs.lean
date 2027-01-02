/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.QuotApps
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
# Arguments of datatypes that hold both function values and values of quotients

The program doesn't compare the values of a datatype with fields of function types. A dispatcher may still take such
values where each field is of a type that the program compares, as a quotient, or is a function value of a first-order type,
or is of such a datatype again (`HoldData`). Two values of one lowering then have the same constructors, with equal values in the fields
of compared types and function values of one class in the others. So they are related by way of a third one
(`hold_mid`), with the function values of the first and the compared values of the second: a congruent function value has
equal results on the first and the third (`ArgRel`), and the third and the second are of one class (`CSame`).
-/

namespace Inox.Joined
open Inox.Semantics Inox.Bridge Inox.Lowered
open Inox.Quotient (HasE Veq ArgRel ArgsRel ArgFn FieldRel FieldRels CongruentT dataT GoodArg cmpT cmpA)

/-- A kind of the fields of the datatypes `Mc`: codes of function values of first-order function types, such
datatypes, and the kinds `B` of values that the program compares. -/
def holdFieldB (Ps : Program) (τc : Id → Ty) (Mc : Id → Bool) (B : LK → Bool) : LK → Bool
  | .code g => foFnB Ps (τc g)
  | .data s => Mc s || B (.data s)
  | k => B k

/-- The constructions of the datatypes `Mc` have fields of the kinds `holdFieldB`, of the types `τ` of these, at one
instance of type arguments. The program doesn't compare their values, and their sorts and constructors have no equality of
their own. They are lowered to constructions, one constructor to one, of fields of types that the query
compares, and are their own representatives. -/
structure HoldData (Ps : Program) (K : CMap) (C : Codes) (D : List Data) (S : List Id) (τc : Id → Ty) (τ : LK → Ty)
    (B : LK → Bool) (Mc : Id → Bool) : Prop where
  ty : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc s = true → ∃ s' Fs, τ (.data s) = .ADTType s' tps ∧
    ctorTys (pCs Ps) (pSs Ps) s' tps c = some Fs ∧ erase_all Fs = ks.map τ ∧
    Inox.Quotient.fieldTys Ps c tps = some (ks.map τ) ∧ sortEq (pSs Ps) s' = false ∧
    Inox.Quotient.ctorSort Ps c = some s' ∧ sort_equality Ps c = none
  cmp : ∀ s, Mc s = true → ∃ s' tps, τ (.data s) = .ADTType s' tps ∧
    cmpT (Inox.Quotient.cmpSorts Ps) false (.ADTType s' tps) = false
  fields : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc s = true → ks.all (holdFieldB Ps τc Mc B) = true
  rep : ∀ c tps s ks, K.kinds c tps = some (s, ks) → Mc s = true → ∀ vs, C.rep c tps vs = vs
  targs : ∀ c tps tps' s ks ks', K.kinds c tps = some (s, ks) → K.kinds c tps' = some (s, ks') →
    Mc s = true → tps = tps'
  inj : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d
  low : ∀ c tps s ks c', K.kinds c tps = some (s, ks) → Mc s = true → K c tps = some c' →
    ∀ d i fs, findCtor D c' = some (d, i, fs) → ∀ T ∈ fs.map Prod.snd, qArgF D S T = true
  code : ∀ g, τ (.code g) = τc g

section
variable {O : Oracle} {Ps : Program} {K : CMap} {C : Codes} {CT : DCodes} {Cd : Vals} {D : List Data}
  {S : List Id} {τc : Id → Ty} {τ : LK → Ty} {B : LK → Bool} {Mc : Id → Bool} {Rep : Id → List Ty → Value → Prop}

theorem vk_hold_data (H : HoldData Ps K C D S τc τ B Mc) {s c : Id} {tps : List Ty} {ks : List LK} {xs : List Value}
    (hk0 : K.kinds c tps = some (s, ks)) (hk : Mc s = true) {v' : Value}
    (h : VK K C (.data s) (.ADTV c tps xs) v' CT) :
    ∃ c' t' xs', v' = .ADTV c' t' xs' ∧ K c tps = some c' ∧ VKs K C ks xs xs' CT := by
  obtain ⟨_, _, _, c1, t1, tps0, ks0, xs', e1, rfl, hc1, hk1, hx⟩ := vk_data_inv h
  cases e1
  obtain rfl := H.targs _ _ _ _ _ _ hk0 hk1 hk
  rw [hk0] at hk1
  cases hk1
  rw [H.rep _ _ _ _ hk0 hk] at hx
  exact ⟨c1, t1, xs', rfl, hc1, hx⟩

/-- The function values of the dispatchers are of their types, and congruent. -/
def HoldCodes (O : Oracle) (Ps : Program) (Cd : Vals) (τc : Id → Ty) (Rep : Id → List Ty → Value → Prop) : Prop :=
  ∀ g v, Cd.code g v → TCV O Ps (τc g) v ∧ ∀ ts u, τc g = .FunctionType ts u → CongruentT O Ps Rep ts u v

/-- The values of the compared kinds `B` are of the types of the kinds, and equal to themselves. -/
def HoldBase (O : Oracle) (Ps : Program) (K : CMap) (Cd : Vals) (τ : LK → Ty) (B : LK → Bool)
    (Rep : Id → List Ty → Value → Prop) : Prop :=
  ∀ k v, B k = true → Has K.kinds Cd k v → TCV O Ps (τ k) v ∧
    cmpT (Inox.Quotient.cmpSorts Ps) false (τ k) = true ∧ ArgRel O Ps Rep (τ k) v v

/-- A code field holds the same function value as itself. -/
theorem fieldRel_code {t : Ty} {w : Value} (hk : foFnB Ps t = true)
    (hc : ∀ ts u, t = .FunctionType ts u → CongruentT O Ps Rep ts u w) :
    FieldRel O Ps Rep (ArgFn O Ps Rep) t w w := by
  cases he : t with
  | FunctionType ts u =>
    rw [he] at hk
    simp only [foFnB, Bool.and_eq_true] at hk
    have c0 := (Inox.Quotient.cmpArgs_of_cmpA hk.1).2
    have e := Inox.Quotient.congruentT_iff (O := O) (Rep := Rep) (f := w)
      (fun t ht => ⟨(c0 t ht).1, Inox.Quotient.adtCmp_of_cmpT (c0 t ht).2⟩)
      (Inox.Quotient.fnFree_of_cmpT hk.2) (Inox.Quotient.adtCmp_of_cmpT hk.2)
    exact .fn hk.1 hk.2 ⟨rfl, e.1 (hc ts u he)⟩
  | _ => rw [he] at hk; simp [foFnB] at hk

theorem fieldRel_cmp {t : Ty} {a b : Value} (hc : cmpT (Inox.Quotient.cmpSorts Ps) false t = true)
    (h : ArgRel O Ps Rep t a b) : FieldRel O Ps Rep (ArgFn O Ps Rep) t a b :=
  .cmp hc ((Inox.Quotient.argRel_data (Inox.Quotient.dataT_of_cmpT hc) (Inox.Quotient.adtCmp_of_cmpT hc)).1 h)

/-- **Values of the kinds of the fields of datatypes of `Mc` are of the types of the kinds, and related to themselves
field by field**, and position by position. -/
theorem hold_self_all (H : HoldData Ps K C D S τc τ B Mc) (hB : HoldBase O Ps K Cd τ B Rep)
    (hc : HoldCodes O Ps Cd τc Rep) {k : LK} {v : Value} (h : Has K.kinds Cd k v) :
    (holdFieldB Ps τc Mc B k = true → TCV O Ps (τ k) v ∧ FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) v v) ∧
    ∀ ks vs, k = .tuple ks → v = .TupleV vs → ks.all (holdFieldB Ps τc Mc B) = true →
      TCVL O Ps (ks.map τ) vs ∧ FieldRels O Ps Rep (ArgFn O Ps Rep) (ks.map τ) vs vs := by
  have base : ∀ {k v}, Has K.kinds Cd k v → B k = true →
      TCV O Ps (τ k) v ∧ FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) v v := fun h hk =>
    have ⟨h1, h2, h3⟩ := hB _ _ hk h
    ⟨h1, fieldRel_cmp h2 h3⟩
  have h0 := h
  induction h with
  | @code g w hw =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    rw [H.code]
    exact ⟨(hc g w hw).1, fieldRel_code hk (hc g w hw).2⟩
  | tupleNil =>
    exact ⟨fun hk => base h0 hk, fun ks vs e1 e2 _ => by cases e1; cases e2; exact ⟨.nil, .nil⟩⟩
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine ⟨fun hk => base h0 hk, fun ks' vs' e1 e2 hk => ?_⟩
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    have a := (ih hv).1 hk.1
    have b := (ihr hvs).2 _ _ rfl rfl hk.2
    exact ⟨.cons a.1 b.1, .cons a.2 b.2⟩
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · obtain ⟨s', Fs, hδ, hF, hFs, hft, heq, hcs, hse⟩ := H.ty _ _ _ _ hk0 hm
      obtain ⟨_, _, hδ', hnc⟩ := H.cmp s hm
      rw [hδ] at hδ'
      obtain ⟨rfl, rfl⟩ := Ty.ADTType.inj hδ'
      have b := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm)
      rw [hδ]
      exact ⟨.adt hF (hFs ▸ b.1) (by simp [heq]) rfl, .data hnc hcs hse hft b.2⟩
    · exact base h0 (hk.resolve_left hm)
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk => base h0 hk, fun _ _ h => by cases h⟩

/-- **Values of a datatype of `Mc` that are lowered to one value are related by way of a third one**, which has the
function values of the first and the compared values of the second. -/
theorem hold_mid_all [ByResults] [EvalAdmits (.admitted O Ps) Ps] (off : ¬ByResults.on)
    (H : HoldData Ps K C D S τc τ B Mc) (hB : HoldBase O Ps K Cd τ B Rep) (hc : HoldCodes O Ps Cd τc Rep)
    (hBm : ∀ k a b v', B k = true → Has K.kinds Cd k a → Has K.kinds Cd k b → VK K C k a v' CT → VK K C k b v' CT →
      ArgRel O Ps Rep (τ k) a b)
    (hcm : ∀ g a b v', Has K.kinds Cd (.code g) a → Has K.kinds Cd (.code g) b → VK K C (.code g) a v' CT →
      VK K C (.code g) b v' CT → CSame O Ps (τc g) a b) {k : LK} {a : Value} (ha : Has K.kinds Cd k a) :
    (holdFieldB Ps τc Mc B k = true → ∀ {b v' : Value}, Has K.kinds Cd k b → VK K C k a v' CT → VK K C k b v' CT →
      ∃ c, FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) a c ∧ CSame O Ps (τ k) c b) ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → ks.all (holdFieldB Ps τc Mc B) = true → ∀ {bs vs' : List Value},
      Has K.kinds Cd (.tuple ks) (.TupleV bs) → VKs K C ks as vs' CT → VKs K C ks bs vs' CT →
      ∃ cs, FieldRels O Ps Rep (ArgFn O Ps Rep) (ks.map τ) as cs ∧ RelTs (CSame O Ps) (ks.map τ) cs bs := by
  have base : ∀ {k a b v'}, Has K.kinds Cd k a → B k = true → Has K.kinds Cd k b → VK K C k a v' CT → VK K C k b v' CT →
      ∃ c, FieldRel O Ps Rep (ArgFn O Ps Rep) (τ k) a c ∧ CSame O Ps (τ k) c b := fun {k a b v'} ha hk hb h1 h2 =>
    ⟨b, fieldRel_cmp (hB _ _ hk ha).2.1 (hBm _ _ _ _ hk ha hb h1 h2),
      .step (cstep_self (selfT_of_tcv (hB _ _ hk hb).1 fun on => absurd on off))⟩
  have h0 := ha
  induction ha with
  | @code g w hw =>
    refine ⟨fun hk b v' hb h1 h2 => ?_, fun _ _ h => by cases h⟩
    rw [H.code]
    exact ⟨w, fieldRel_code hk (hc g w hw).2, hcm _ _ _ _ (.code hw) hb h1 h2⟩
  | tupleNil =>
    refine ⟨fun hk b v' hb h1 h2 => base h0 hk hb h1 h2, fun ks as e1 e2 _ bs vs' hb _ _ => ?_⟩
    cases e1; cases e2; cases hb
    exact ⟨[], .nil, trivial⟩
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine ⟨fun hk b v' hb h1 h2 => base h0 hk hb h1 h2, fun ks' as e1 e2 hk bs vs' hb h1 h2 => ?_⟩
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases hb with
    | tupleCons hb hbs =>
      match vs', h1, h2 with
      | _ :: _, h1, h2 =>
        simp only [VKs] at h1 h2
        obtain ⟨c, c1, c2⟩ := (ih hv).1 hk.1 hb h1.1 h2.1
        obtain ⟨cs, d1, d2⟩ := (ihr hvs).2 _ _ rfl rfl hk.2 hbs h1.2 h2.2
        exact ⟨c :: cs, .cons c1 d1, c2, d2⟩
      | [], h1, _ => simp [VKs] at h1
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk b v' hb h1 h2 => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · cases hb with
      | @data _ d tps2 ks2 ys hk2 hys _ =>
      obtain ⟨c1, t1, xs', rfl, hc1, hx⟩ := vk_hold_data H hk0 hm h1
      obtain ⟨c2, t2, ys', e, hc2, hy⟩ := vk_hold_data H hk2 hm h2
      cases e
      obtain rfl := H.inj _ _ _ _ _ hc1 hc2
      obtain rfl := H.targs _ _ _ _ _ _ hk0 hk2 hm
      rw [hk0] at hk2
      cases hk2
      obtain ⟨cs, d1, d2⟩ := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm) hys hx hy
      obtain ⟨s', Fs, hδ, hF, hFs, hft, heq, hcs, hse⟩ := H.ty _ _ _ _ hk0 hm
      obtain ⟨_, _, hδ', hnc⟩ := H.cmp s hm
      rw [hδ] at hδ'
      obtain ⟨rfl, rfl⟩ := Ty.ADTType.inj hδ'
      rw [hδ]
      exact ⟨.ADTV c tps cs, .data hnc hcs hse hft d1, csame_adt hF heq (fun on => absurd on off) (hFs ▸ d2)⟩
    · exact base h0 (hk.resolve_left hm) hb h1 h2
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk b v' hb h1 h2 => base h0 hk hb h1 h2, fun _ _ h => by cases h⟩

/-- **A dispatcher may take arguments of the datatypes of `Mc`** (`ArgKind`). -/
theorem argKind_hold [ByResults] {L : LSig} [EvalAdmits (.admitted O Ps) Ps] (off : ¬ByResults.on) {σ : Id → Id}
    {Da : Id → List Ty} {Eb E' : Id → Bool} {N : Ty → Prop}
    (H : HoldData Ps L.cmap C D S τc (dispArgTy σ Da τc) B Mc)
    (hB : HoldBase O Ps L.cmap Cd (dispArgTy σ Da τc) B Rep) (hc : HoldCodes O Ps Cd τc Rep)
    (hBm : ∀ k a b v', B k = true → Has L.kinds Cd k a → Has L.kinds Cd k b → VK L.cmap C k a v' CT →
      VK L.cmap C k b v' CT → ArgRel O Ps Rep (dispArgTy σ Da τc k) a b)
    (hcm : ∀ g a b v', Has L.kinds Cd (.code g) a → Has L.kinds Cd (.code g) b → VK L.cmap C (.code g) a v' CT →
      VK L.cmap C (.code g) b v' CT → CSame O Ps (τc g) a b) {s : Id} (hs : Mc s = true) :
    ArgKind O Ps L C Cd CT Rep Eb E' Da σ N τc (.data s) := by
  obtain ⟨s', tps, hδ, hnc⟩ := H.cmp s hs
  have hf : holdFieldB Ps τc Mc B (.data s) = true := by simp [holdFieldB, hs]
  refine .hold (by rw [hδ]; rfl) (by rw [hδ]; exact hnc) (fun v hv => ?_) fun a b v' ha hb h1 h2 => ?_
  · have h := (hold_self_all H hB hc hv).1 hf
    rw [hδ] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [GoodArg, hnc, Bool.false_eq_true, ite_false]
    exact h.2
  · obtain ⟨c, c1, c2⟩ := (hold_mid_all off H hB hc hBm hcm ha).1 hf hb h1 h2
    rw [hδ] at c1 c2 ⊢
    refine ⟨c, ?_, c2⟩
    simp only [ArgRel, hnc, Bool.false_eq_true, ite_false]
    exact c1

/-- **The lowerings of values of the datatypes of `Mc` go by their SMT values** (`LowMove`), where those of the compared
kinds do. -/
theorem lowMove_hold_all [FunTyping] (hD : DataOk D) (H : HoldData Ps K C D S τc τ B Mc)
    (hBv : ∀ k, B k = true → LowMove K C Cd CT D S k) {k : LK} {a : Value} (ha : Has K.kinds Cd k a) :
    (holdFieldB Ps τc Mc B k = true → ∀ {b c x' y' : Value} {U : Ty}, Has K.kinds Cd k b → Has K.kinds Cd k c →
      VK K C k a x' CT → VK K C k b y' CT → HasV D x' U → HasV D y' U → qArgF D S U = true →
        trV D x' = trV D y' → VK K C k c y' CT → VK K C k c x' CT) ∧
    ∀ ks as, k = .tuple ks → a = .TupleV as → ks.all (holdFieldB Ps τc Mc B) = true →
      ∀ {bs cs xs' ys' : List Value} {Us : List Ty}, Has K.kinds Cd (.tuple ks) (.TupleV bs) →
      Has K.kinds Cd (.tuple ks) (.TupleV cs) → VKs K C ks as xs' CT → VKs K C ks bs ys' CT →
      List.Forall₂ (HasV D) xs' Us → List.Forall₂ (HasV D) ys' Us → (∀ U ∈ Us, qArgF D S U = true) →
      xs'.map (trV D) = ys'.map (trV D) → VKs K C ks cs ys' CT → VKs K C ks cs xs' CT := by
  have h0 := ha
  induction ha with
  | @code g w hw =>
    refine ⟨fun _ b c x' y' U _ _ hx hy _ _ _ h hz => ?_, fun _ _ h => by cases h⟩
    obtain ⟨_, _, _, _, _, -, rfl, -⟩ := vk_code_clo hx
    obtain ⟨_, _, _, _, _, -, rfl, -⟩ := vk_code_clo hy
    simp only [trV, Smtm.SmtValue.Numeral.injEq] at h
    rw [h]; exact hz
  | tupleNil =>
    refine ⟨fun hk _ _ _ _ _ hb hc hx hy t1 t2 hU h hz => hBv _ hk h0 hb hc hx hy t1 t2 hU h hz,
      fun ks as e1 e2 _ bs cs xs' ys' Us _ hc hx _ _ _ _ _ _ => ?_⟩
    cases e1; cases e2; cases hc
    exact hx
  | @tupleCons k ks v vs hv hvs ih ihr =>
    refine ⟨fun hk _ _ _ _ _ hb hc hx hy t1 t2 hU h hz => hBv _ hk h0 hb hc hx hy t1 t2 hU h hz,
      fun ks' as e1 e2 hk bs cs xs' ys' Us hb hc hx hy t1 t2 hU h hz => ?_⟩
    cases e1; cases e2
    simp only [List.all_cons, Bool.and_eq_true] at hk
    cases hb with
    | tupleCons hb hbs =>
    cases hc with
    | tupleCons hc hcs =>
      match xs', ys', hx, hy, t1, t2, h, hz with
      | x' :: xs', y' :: ys', hx, hy, .cons t1 ts1, .cons t2 ts2, h, hz =>
        simp only [VKs] at hx hy hz ⊢
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨(ih hv).1 hk.1 hb hc hx.1 hy.1 t1 t2 (hU _ (.head _)) h.1 hz.1,
          (ihr hvs).2 _ _ rfl rfl hk.2 hbs hcs hx.2 hy.2 ts1 ts2 (fun U hm => hU U (.tail _ hm)) h.2 hz.2⟩
      | [], _, hx, _, _, _, _, _ => simp [VKs] at hx
      | _ :: _, [], _, hy, _, _, _, _ => simp [VKs] at hy
  | @data s c tps ks xs hk0 hxs _ ih =>
    refine ⟨fun hk b z x' y' U hb hz hx hy h1 h2 hU h hzy => ?_, fun _ _ h => by cases h⟩
    simp only [holdFieldB, Bool.or_eq_true] at hk
    by_cases hm : Mc s = true
    · cases hb with
      | @data _ d tps2 ks2 ys hk2 hys _ =>
      cases hz with
      | @data _ e tps3 ks3 zs hk3 hzs _ =>
      obtain ⟨c1, t1, xs', rfl, hc1, hxk⟩ := vk_hold_data H hk0 hm hx
      obtain ⟨c2, t2, ys', rfl, hc2, hyk⟩ := vk_hold_data H hk2 hm hy
      obtain ⟨c3, t3, zs', e3, hc3, hzk⟩ := vk_hold_data H hk3 hm hzy
      cases e3
      cases U <;> try simp only [HasV] at h1 h2
      rename_i n us
      cases us with
      | cons => simp only [HasV] at h1
      | nil =>
      simp only [HasV] at h1 h2
      obtain ⟨rfl, d1, i1, fs1, hf1, -, hv1⟩ := h1
      obtain ⟨rfl, d2, i2, fs2, hf2, -, hv2⟩ := h2
      have l1 := (hasVs_iff.mp hv1).length_eq
      have l2 := (hasVs_iff.mp hv2).length_eq
      simp only [List.length_map] at l1 l2
      obtain ⟨rfl, hmap⟩ := (trV_adt_eq hD hf1 hf2 l1 l2).1 h
      obtain rfl := H.inj _ _ _ _ _ hc1 hc2
      obtain rfl := H.inj _ _ _ _ _ hc1 hc3
      obtain rfl := H.targs _ _ _ _ _ _ hk0 hk2 hm
      obtain rfl := H.targs _ _ _ _ _ _ hk0 hk3 hm
      rw [hk0] at hk2 hk3
      cases hk2
      cases hk3
      rw [hf1] at hf2
      cases hf2
      have hr := (ih hxs).2 ks xs rfl rfl (H.fields _ _ _ _ hk0 hm) hys hzs hxk hyk (hasVs_iff.mp hv1)
        (hasVs_iff.mp hv2) (H.low _ _ _ _ _ hk0 hm hc1 _ _ _ hf1) hmap hzk
      exact vk_data.mpr (.mk hc1 hk0 (vks_rels.mp (by rw [H.rep _ _ _ _ hk0 hm]; exact hr)))
    · exact hBv _ (hk.resolve_left hm) h0 hb hz hx hy h1 h2 hU h hzy
  | int _ | bool _ | prim _ | any _ | wrap _ | mset _ _ _ _ _ | mmap _ _ _ _ _ _ _ _ _ _ | bv _ | char _ | unit
  | real _ | sbv _ | fn _ | fp _ _ | rm _ | str _ | tupd _ _ | truth _ _ =>
    exact ⟨fun hk _ _ _ _ _ hb hc hx hy t1 t2 hU h hz => hBv _ hk h0 hb hc hx hy t1 t2 hU h hz,
      fun _ _ h => by cases h⟩

theorem lowMove_hold [FunTyping] (hD : DataOk D) (H : HoldData Ps K C D S τc τ B Mc)
    (hBv : ∀ k, B k = true → LowMove K C Cd CT D S k) {s : Id} (hs : Mc s = true) : LowMove K C Cd CT D S (.data s) :=
  fun ha hb hc hx hy t1 t2 hU h hz =>
    (lowMove_hold_all hD H hBv ha).1 (by simp [holdFieldB, hs]) hb hc hx hy t1 t2 hU h hz

end

end Inox.Joined
