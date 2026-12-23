/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LeafTcv
import Inox.Joined.MapRel

/-!
# Type-checked closures take the same values to the same values

Two values are the same (`S n` for every `n`) when nothing that Inox evaluates tells them apart:
closures when they have the same values on all the arguments of their types, the other values part
by part. A type-checked closure may take closures as arguments, apply them, keep them in values and
pass them on, so that its results at arguments that are the same are the same isn't clear from its
code. The proof takes "the same" as the leaf relation of the typed relation (`sameLeaf`): evaluation
then keeps the relation (`tr_congr_leaf`), as closures that are the same give related results
(`sameLeaf_ok`), and values related both ways are the same (`same_of_trq`).
-/

namespace Inox.Joined
open Inox.Semantics

/-- `S n` says that values are the same as far as `n` nested applications tell: what the proofs
need of `same-upto` of `semantics.md`, with the answers of `O` to the questions. -/
structure SameUpto (O : Oracle) (P : Program) (S : Int → Value → Value → Prop) : Prop where
  zero : ∀ {n a b}, n ≤ 0 → S n a b
  clo : ∀ {n ps b e g}, 0 < n → (S n (.ClosureV ps b e) g ↔ (∃ ps' b' e', g = .ClosureV ps' b' e') ∧
    ∀ vs, O.have_types P (.Env [] []) vs
        (erase_all (O.resolve_all (env_types e) (param_types ps))) = true →
      (∀ m x, apply O P true m (.ClosureV ps b e) vs ≠ .Ok x ∧ apply O P true m g vs ≠ .Ok x) ∨
      ∃ m x y, apply O P true m (.ClosureV ps b e) vs = .Ok x ∧ apply O P true m g vs = .Ok y ∧
        S (n - 1) x y)
  tuple : ∀ {n xs ys}, 0 < n → (S n (.TupleV xs) (.TupleV ys) ↔ List.Forall₂ (S n) xs ys)
  adt : ∀ {n s tps c t xs d t' ys Fs}, 0 < n → sortEq (pSs P) s = false →
    ctorTys (pCs P) (pSs P) s tps c = some Fs →
    (S n (.ADTV c t xs) (.ADTV d t' ys) ↔ c = d ∧ List.Forall₂ (S n) xs ys)
  fo : ∀ {n T a b}, 0 < n → FoTy P T → valTy (pCs P) (pSs P) T a = true →
    valTy (pCs P) (pSs P) T b = true → (S n a b ↔ canonD a = canonD b)
  map : ∀ {n K k t k' t' xs ys d e}, 0 < n → FoTy P K →
    (∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true) →
    (∀ y ∈ ys, valTy (pCs P) (pSs P) K (entryKey y) = true) →
    (S n (.MapV k t xs d) (.MapV k' t' ys e) ↔
      S n d e ∧ LookR (S n) xs ys d e ∧ LookR (S n) ys xs e d)

/-- More fuel keeps the values of applications. -/
def ApplyMono (O : Oracle) (P : Program) : Prop :=
  ∀ n m, n ≤ m → ∀ f vs x, apply O P true n f vs = .Ok x → apply O P true m f vs = .Ok x

theorem ApplyMono.unique {O : Oracle} {P : Program} (h : ApplyMono O P) {n m : Int} {f : Value}
    {vs : List Value} {x y : Value} (hx : apply O P true n f vs = .Ok x)
    (hy : apply O P true m f vs = .Ok y) : x = y := by
  have h1 := h n (max n m) (by omega) _ _ _ hx
  have h2 := h m (max n m) (by omega) _ _ _ hy
  rw [h1] at h2; cases h2; rfl

/-- Types whose values are those of `TCVA A` exactly where Inox types them. -/
def ArgsTold (A : Ask) (O : Oracle) (P : Program) (Ts : List Ty) : Prop :=
  ∀ xs, O.have_types P (.Env [] []) xs Ts = true ↔ TCVLA A P Ts xs

/-- The maps of which `A` holds have each class of first-order keys at most once. -/
def KeysOnce (A : Ask) (P : Program) (K V : Ty) : Prop :=
  ∀ k t xs d, A (.MapType K V) (.MapV k t xs d) →
    (∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true) → ∀ κ, (clsE κ xs).length ≤ 1

/-- One step of `SameTy`: what a type is made of, of types of `E`. -/
inductive SameStep (A : Ask) (O : Oracle) (P : Program) (E : Ty → Prop) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) : SameStep A O P E T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, E T) : SameStep A O P E (.TupleType Ts)
  | adt {s : Id} {tps : List Ty} (heq : sortEq (pSs P) s = false)
      (h : ∀ c Fs, ctorTys (pCs P) (pSs P) s tps c = some Fs → ∀ T ∈ erase_all Fs, E T) :
      SameStep A O P E (.ADTType s tps)
  | map {K V : Ty} (hK : FoTy P K) (hV : CmpP P V) (hn : ¬FoTy P (.MapType K V))
      (hA : KeysOnce A P K V) (h : E V) : SameStep A O P E (.MapType K V)
  | fn {Ts : List Ty} {U : Ty} (hG : ArgsTold A O P Ts) (h : E U) :
      SameStep A O P E (.FunctionType Ts U)

/-- Types whose values are told apart by what evaluation finds of them: first-order types, tuples,
datatypes without an equality of their own, recursive ones included, maps of first-order keys, and
function types of such results. -/
def SameTy (A : Ask) (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∃ E : Ty → Prop, E T ∧ ∀ T, E T → SameStep A O P E T

theorem SameTy.step {A : Ask} {O : Oracle} {P : Program} {T : Ty} (h : SameTy A O P T) :
    SameStep A O P (SameTy A O P) T := by
  obtain ⟨E, h, hE⟩ := h
  cases hE T h with
  | fo h1 => exact .fo h1
  | tuple h1 => exact .tuple fun T hT => ⟨E, h1 T hT, hE⟩
  | adt heq h1 => exact .adt heq fun c Fs hF T hT => ⟨E, h1 c Fs hF T hT, hE⟩
  | map hK hV hn hA h1 => exact .map hK hV hn hA ⟨E, h1, hE⟩
  | fn hG h1 => exact .fn hG ⟨E, h1, hE⟩

theorem SameTy.of_step {A : Ask} {O : Oracle} {P : Program} {T : Ty} (h : SameStep A O P (SameTy A O P) T) :
    SameTy A O P T := by
  refine ⟨fun T => SameStep A O P (SameTy A O P) T, h, fun T h => ?_⟩
  cases h with
  | fo h => exact .fo h
  | tuple h => exact .tuple fun T hT => (h T hT).step
  | adt heq h => exact .adt heq fun c Fs hF T hT => (h c Fs hF T hT).step
  | map hK hV hn hA h => exact .map hK hV hn hA h.step
  | fn hG h => exact .fn hG h.step

/-- Closures of a function type that are the same, as a leaf relation. -/
def sameLeaf (A : Ask) (O : Oracle) (P : Program) (S : Int → Value → Value → Prop) : LeafRel :=
  askLeaf A P fun Ts U b c => (∀ n, S n b c) ∧ TCVA A P (.FunctionType Ts U) b ∧
    TCVA A P (.FunctionType Ts U) c ∧ ArgsTold A O P Ts ∧ SameTy A O P U

section
variable {A : Ask} {O : Oracle} {P : Program} {S : Int → Value → Value → Prop}

set_option linter.unusedSectionVars false

instance [EvalAdmits A P] : Takes A P (some (sameLeaf A O P S)) :=
  inferInstanceAs (Takes A P (some (askLeaf A P _)))

theorem tcv_valTy {T : Ty} {v : Value} (h : TCVA A P T v) : valTy (pCs P) (pSs P) T v = true :=
  tr_valTy (tcv_tr (Ws := fun _ => True) (l := none) h)

theorem trq_sameLeaf {T : Ty} {a b : Value} (h : TRq (· = O) P (some (sameLeaf A O P S)) T a b) :
    TCW O P T a ∧ TCW O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => ⟨h.2.1.weak, h.2.2.1.weak⟩⟩

variable [EvalAdmits A P] [CollsOk A O P] (hO : O.SoundRest) (hM : CallMono O P)
  (hA : ApplyMono O P) (hS : SameUpto O P S)
include hO hM hA hS

omit hM hA in
/-- Applications of closures that are the same, to arguments of their types: both have no value, or
both have one and these are the same. -/
theorem same_apply {Ts : List Ty} {U : Ty} {f g : Value} {n : Int} (hn : 0 < n) (h : S n f g)
    (hf : TCVA A P (.FunctionType Ts U) f) (hG : ArgsTold A O P Ts) {vs : List Value}
    (hv : TCVLA A P Ts vs) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m g vs ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m g vs = .Ok y ∧ S (n - 1) x y := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  refine ((hS.clo hn).mp h).2 vs ?_
  rw [tcv_params hO hf]
  exact (hG vs).mpr hv

omit hO hM hA hS in
theorem keys_valTy {K V : Ty} {xs : List MapEntry}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ xs → TCVA A P K k ∧ TCVA A P V w) :
    ∀ x ∈ xs, valTy (pCs P) (pSs P) K (entryKey x) = true
  | .MapEntry k w, hm => tcv_valTy (h k w hm).1

omit hO hM hA hS in
theorem forall₂_symm {n : Int} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b, TCVA A P T a → TCVA A P T b → S n a b → S n b a) →
    TCVLA A P Ts xs → TCVLA A P Ts ys → List.Forall₂ (S n) xs ys → List.Forall₂ (S n) ys xs
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, ih, .cons ha ta, .cons hb tb, .cons h t =>
    .cons (ih _ (.head _) _ (.head _) _ ha hb h)
      (forall₂_symm (fun T hT a hm => ih T (.tail _ hT) a (.tail _ hm)) ta tb t)

omit hO hM hA hS in
theorem forall₂_of_trq {n : Int} {l : Leaf} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b, TCVA A P T a → TCVA A P T b → TRq Ws P l T a b → TRq Ws P l T b a →
      S n a b) → TCVLA A P Ts xs → TCVLA A P Ts ys →
    TRLq Ws P l Ts xs ys → TRLq Ws P l Ts ys xs → List.Forall₂ (S n) xs ys
  | [], _, _, _, _, _, h, _ => by cases h; exact .nil
  | _ :: _, _, _, ih, hx, hy, h, h' => by
    cases hx with | cons hx tx =>
    cases hy with | cons hy ty =>
    cases h with | cons h t =>
    cases h' with | cons h' t' =>
    exact .cons (ih _ (.head _) _ (.head _) _ hx hy h h')
      (forall₂_of_trq (fun T hT a hm => ih T (.tail _ hT) a (.tail _ hm)) tx ty t t')

omit hO hM hA hS in
theorem trlq_same : ∀ {l : Leaf} {Ts : List Ty} {xs ys zs : List Value},
    (∀ T ∈ Ts, ∀ a ∈ xs, ∀ b c, TRq Ws P l T a b → (∀ n, S n b c) → TCVA A P T b → TCVA A P T c →
      TRq Ws P l T a c) →
    TRLq Ws P l Ts xs ys → (∀ n, 0 < n → List.Forall₂ (S n) ys zs) → (∀ {n a b}, n ≤ 0 → S n a b) →
    TCVLA A P Ts ys → TCVLA A P Ts zs → TRLq Ws P l Ts xs zs
  | _, _, _, _, _, _, .nil, _, _, _, hc => by cases hc; exact .nil
  | _, _, _, _, _, ih, .cons h t, hs, h0, hb, hc => by
    cases hb with
    | cons hb tb =>
    cases hc with
    | cons hc tc =>
      refine .cons (ih _ (.head _) _ (.head _) _ _ h (fun n => ?_) hb hc) (trlq_same
        (fun T hT a hm => ih T (.tail _ hT) a (.tail _ hm)) t (fun n hn => ?_) h0 tb tc)
      · by_cases hn : 0 < n
        · cases hs n hn with | cons h _ => exact h
        · exact h0 (by omega)
      · cases hs n hn with | cons _ h => exact h

omit hA in
/-- Values that are the same are so the other way around. -/
theorem same_symm : ∀ {T : Ty} (_ : SameTy A O P T) (n : Int) (a : Value) {b : Value},
    TCVA A P T a → TCVA A P T b → S n a b → S n b a := by
  intro T hT n a b ha hb h
  by_cases hn : 0 < n
  case neg => exact hS.zero (by omega)
  cases hT.step with
  | fo hT =>
    exact (hS.fo hn hT (tcv_valTy hb) (tcv_valTy ha)).mpr
      ((hS.fo hn hT (tcv_valTy ha) (tcv_valTy hb)).mp h).symm
  | @tuple Ts hTs =>
    obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
    obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
    exact (hS.tuple hn).mpr (forall₂_symm (fun T hT a hm _ =>
      have := List.sizeOf_lt_of_mem hm
      same_symm (hTs T hT) n a) hx hy ((hS.tuple hn).mp h))
  | @adt s tps heq hTs =>
    obtain ⟨c, xs, Fs, rfl, hF, hx⟩ := tcv_adt ha
    obtain ⟨d, ys, Gs, rfl, hG, hy⟩ := tcv_adt hb
    obtain ⟨rfl, hl⟩ := (hS.adt hn heq hF).mp h
    rw [hF] at hG; cases hG
    exact (hS.adt hn heq hF).mpr ⟨rfl, forall₂_symm (fun T hT a hm _ =>
      have := List.sizeOf_lt_of_mem hm
      same_symm (hTs _ _ hF T hT) n a) hx hy hl⟩
  | @map K V hK _ _ _ hV =>
    obtain ⟨k, t, xs, d, rfl, hx, hd, -⟩ := tcv_map ha
    obtain ⟨k', t', ys, e, rfl, hy, he, -⟩ := tcv_map hb
    have kx := keys_valTy hx
    have ky := keys_valTy hy
    obtain ⟨h1, h2, h3⟩ := (hS.map hn hK kx ky).mp h
    have hd1 := same_symm hV n d hd he h1
    exact (hS.map hn hK ky kx).mpr ⟨hd1, h3, h2⟩
  | fn hG hU =>
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure hb
    refine (hS.clo hn).mpr ⟨tcv_closure ha, fun vs hv => ?_⟩
    rw [tcv_params hO hb] at hv
    have hv := (hG vs).mp hv
    rcases same_apply hO hS hn h ha hG hv with h | ⟨m, x, y, hx, hy, h⟩
    · exact .inl fun m x => (h m x).symm
    · exact .inr ⟨m, y, x, hy, hx, same_symm hU (n - 1) x
        (tcva_apply (fun _ => tcva_eval hO hM _) ha hv hx)
        (tcva_apply (fun _ => tcva_eval hO hM _) hb hv hy) h⟩
termination_by _ _ n a => (n.toNat, sizeOf a)

set_option maxRecDepth 2000 in
omit hA in
/-- A value that is the same as a related one is related. -/
theorem trq_same : ∀ {T : Ty} (_ : SameTy A O P T) (a : Value) {b c : Value},
    TRq (· = O) P (some (sameLeaf A O P S)) T a b → (∀ n, S n b c) → TCVA A P T b →
    TCVA A P T c → TRq (· = O) P (some (sameLeaf A O P S)) T a c := by
  intro T hT a b c h hs hb hc
  cases hT.step with
  | fo hT =>
    have h1 := (hS.fo (n := 1) (by omega) hT (tr_valTy_r h) (tcv_valTy hc)).mp (hs 1)
    exact .perm hT (tr_valTy h) (tcv_valTy hc) ((tr_fo h hT).trans h1)
  | @tuple Ts hTs =>
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := tr_tuple_cases h
    obtain ⟨_, h1, hy⟩ := tcv_tuple hb
    cases h1
    obtain ⟨zs, rfl, hz⟩ := tcv_tuple hc
    have hs := fun n (hn : 0 < n) => (hS.tuple hn).mp (hs n)
    exact .tuple (trlq_same (fun T hT a hm _ _ =>
      have := List.sizeOf_lt_of_mem hm
      trq_same (hTs T hT) a) hl hs hS.zero hy hz)
  | @adt s tps heq hTs =>
    obtain ⟨c', t, xs, ys, Fs, rfl, rfl, hF, hl, _⟩ := tr_adt_cases h
    obtain ⟨_, _, Gs, h1, hG, hy⟩ := tcv_adt hb
    cases h1
    rw [hF] at hG; cases hG
    obtain ⟨d, zs, Gs, rfl, hG, hz⟩ := tcv_adt hc
    have hz' := fun n (hn : 0 < n) => (hS.adt hn heq hF).mp (hs n)
    obtain rfl := (hz' 1 (by omega)).1
    rw [hF] at hG; cases hG
    refine .adt hF ?_ (by simp [heq]) rfl
    exact trlq_same (fun T hT a hm _ _ =>
      have := List.sizeOf_lt_of_mem hm
      trq_same (hTs _ _ hF T hT) a) hl (fun n hn => (hz' n hn).2) hS.zero hy hz
  | @map K V hK hV hnf hA' hE =>
    obtain ⟨k, t, xs, d, ys, d', k', t', rfl, rfl⟩ : ∃ k t xs d ys d' k' t',
        a = .MapV k t xs d ∧ b = .MapV k' t' ys d' := by
      obtain ⟨_, _, _, _, rfl, -⟩ := tcv_map (trq_sameLeaf h).1
      obtain ⟨_, _, _, _, rfl, -⟩ := tcv_map (trq_sameLeaf h).2
      exact ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩
    obtain ⟨_, _, _, _, e1, hX, hdd⟩ := tr_map_cls hK hnf h
    cases e1
    obtain ⟨_, _, _, _, e1, hy, hd', hoky, hAy⟩ := tcva_map hb
    cases e1
    obtain ⟨k2, t2, zs, d2, rfl, hz, hd2, hokz, hAz⟩ := tcva_map hc
    obtain ⟨_, _, _, _, e1, _, _, hokx, htx⟩ := tcv_map (trq_sameLeaf h).1
    cases e1
    have ky := keys_valTy hy
    have kz := keys_valTy hz
    have uy := hA' _ _ _ _ hAy ky
    have hsd : ∀ n, S n d' d2 := fun n => by
      by_cases hn : 0 < n
      · exact ((hS.map hn hK ky kz).mp (hs n)).1
      · exact hS.zero (by omega)
    have hl : ∀ κ n, S n (lookupK κ ys d') (lookupK κ zs d2) := fun κ n => by
      by_cases hn : 0 < n
      · obtain ⟨h1, h2, h3⟩ := (hS.map hn hK ky kz).mp (hs n)
        exact lookR_all h1 h2 (fun z hz' => same_symm hO hM hS hE n _
          (tcva_lookupK _ hz hd2) (tcva_lookupK _ hy hd') (h3 z hz')) κ
      · exact hS.zero (by omega)
    refine tr_map_lookup hK hV (fun κ => trc_cls_le (hX κ) (uy κ)) (hA' _ _ _ _ hAz kz)
      (map_keys_valTy h).1 kz (fun κ => ?_) ?_ ⟨⟨hokx, hokz.1⟩, htx, hokz.2⟩
    · have := sizeOf_lookupK κ k t xs d
      exact trq_same hE _ (lookupK_rel (hX κ) hdd) (hl κ) (tcva_lookupK _ hy hd') (tcva_lookupK _ hz hd2)
    · exact trq_same hE d hdd hsd hd' hd2
  | fn hG hU =>
    exact .comp (hs := trivial) h ⟨hs, hb, hc, hG, hU⟩ (tcv_closure (trq_sameLeaf h).1)
      (tcv_closure hc)
termination_by _ _ a => sizeOf a

/-- Closures that are the same give related results at related arguments. -/
theorem sameLeaf_ok : LeafOk (· = O) P (some (sameLeaf A O P S)) := by
  rintro L hL
  cases hL
  refine ⟨trivial, askLeaf_keeps (Ws := (· = O)) rfl (by rintro _ rfl; exact ⟨hO, hM, inferInstance⟩), ?_⟩
  rintro Ts U b c hbc xs ys hxy hy W hW n r hr
  cases hW
  obtain ⟨hs, hb, hc, hG, hU⟩ := hbc
  have hy := leafAsksL_ask.1 hy
  have hn : ∀ n, 0 < n → ∃ m y, apply O P true m c ys = .Ok y ∧ S (n - 1) r y := fun n hn => by
    rcases same_apply hO hS hn (hs n) hb hG hy with h | ⟨m, x, y, hx, hy, h⟩
    · exact absurd hr (h _ _).1
    · rw [hA.unique hr hx]; exact ⟨m, y, hy, h⟩
  obtain ⟨N, r', hr', -⟩ := hn 1 (by omega)
  refine ⟨N, r', fun m hm => hA _ _ hm _ _ _ hr', fun a ha => ?_⟩
  refine trq_same hO hM hS hU _ ha (fun n => ?_) (tcva_apply (fun _ => tcva_eval hO hM _) hb hy hr)
    (tcva_apply (fun _ => tcva_eval hO hM _) hc hy hr')
  by_cases h0 : 0 ≤ n
  · obtain ⟨m, y, hy, h⟩ := hn (n + 1) (by omega)
    rw [hA.unique hr' hy]
    simpa using h
  · exact hS.zero (by omega)

/-- Applications of values related with the leaf relation of closures that are the same. -/
theorem trq_apply {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TRq (· = O) P (some (sameLeaf A O P S)) (.FunctionType Ts U) f g) {xs ys : List Value}
    (hxy : TRLq (· = O) P (some (sameLeaf A O P S)) Ts xs ys) (hx : TCVLA A P Ts xs)
    (hy : TCVLA A P Ts ys) (n : Int) :
    ER (TRq (· = O) P (some (sameLeaf A O P S)) U) (apply O P true n f xs)
      (fun m => apply O P true m g ys) :=
  tr_apply_leaf (Ws := (· = O)) rfl (fun _ => tr_congr_leaf (Ws := (· = O)) rfl hO hM (sameLeaf_ok hO hM hA hS) _)
    (sameLeaf_ok hO hM hA hS) hfg hxy (leafAsksL_ask.2 hx) (leafAsksL_ask.2 hy)

set_option maxRecDepth 2000 in
/-- Values related both ways are the same. -/
theorem same_of_trq : ∀ {T : Ty} (_ : SameTy A O P T) (n : Int) (a : Value) {b : Value},
    TCVA A P T a → TCVA A P T b → TRq (· = O) P (some (sameLeaf A O P S)) T a b → TRq (· = O) P (some (sameLeaf A O P S)) T b a → S n a b := by
  intro T hT n a b ha hb h h'
  by_cases hn : 0 < n
  case neg => exact hS.zero (by omega)
  cases hT.step with
  | fo hT => exact (hS.fo hn hT (tr_valTy h) (tr_valTy_r h)).mpr (tr_fo h hT)
  | @tuple Ts hTs =>
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := tr_tuple_cases h
    obtain ⟨_, _, e1, e2, hl'⟩ := tr_tuple_cases h'
    cases e1; cases e2
    obtain ⟨_, e1, hx⟩ := tcv_tuple ha
    obtain ⟨_, e2, hy⟩ := tcv_tuple hb
    cases e1; cases e2
    exact (hS.tuple hn).mpr (forall₂_of_trq (fun T hT a hm _ ha hb =>
      have := List.sizeOf_lt_of_mem hm
      same_of_trq (hTs T hT) n a ha hb) hx hy hl hl')
  | @adt s tps heq hTs =>
    obtain ⟨c, t, xs, ys, Fs, rfl, rfl, hF, hl, _⟩ := tr_adt_cases h
    obtain ⟨_, _, _, _, Gs, e1, e2, hG, hl', _⟩ := tr_adt_cases h'
    cases e1; cases e2
    rw [hF] at hG; cases hG
    obtain ⟨_, _, _, e1, hG, hx⟩ := tcv_adt ha
    cases e1
    rw [hF] at hG; cases hG
    obtain ⟨_, _, _, e2, hG, hy⟩ := tcv_adt hb
    cases e2
    rw [hF] at hG; cases hG
    exact (hS.adt hn heq hF).mpr ⟨rfl, forall₂_of_trq (fun T hT a hm _ ha hb =>
      have := List.sizeOf_lt_of_mem hm
      same_of_trq (hTs _ _ hF T hT) n a ha hb) hx hy hl hl'⟩
  | @map K V hK _ hnf _ hE =>
    obtain ⟨k, t, xs, d, rfl, hx, hd, -⟩ := tcv_map ha
    obtain ⟨_, _, ys, e, rfl, hX, hdd⟩ := tr_map_cls hK hnf h
    obtain ⟨_, _, _, _, e1, hY, hdd'⟩ := tr_map_cls hK hnf h'
    cases e1
    obtain ⟨_, _, _, _, e1, hy, he, -⟩ := tcv_map hb
    cases e1
    have hl : ∀ κ, S n (lookupK κ xs d) (lookupK κ ys e) := fun κ =>
      have := sizeOf_lookupK κ k t xs d
      same_of_trq hE n _ (tcva_lookupK _ hx hd) (tcva_lookupK _ hy he) (lookupK_rel (hX κ) hdd)
        (lookupK_rel (hY κ) hdd')
    exact (hS.map hn hK (keys_valTy hx) (keys_valTy hy)).mpr ⟨same_of_trq hE n d hd he hdd hdd',
      fun _ _ => hl _, fun _ _ => same_symm hO hM hS hE n _ (tcva_lookupK _ hx hd)
        (tcva_lookupK _ hy he) (hl _)⟩
  | fn hG hU =>
    obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha
    refine (hS.clo hn).mpr ⟨tcv_closure hb, fun vs hv => ?_⟩
    rw [tcv_params hO ha] at hv
    have hv := (hG vs).mp hv
    have hr := tcvl_tr (Ws := (· = O)) (l := some (sameLeaf A O P S)) hv
    by_cases hx : ∃ m x, apply O P true m (.ClosureV ps bd e) vs = .Ok x
    · obtain ⟨m, x, hx⟩ := hx
      obtain ⟨N, y, hxy, hN⟩ := trq_apply hO hM hA hS h hr hv hv m x hx
      have hy := hN N (Int.le_refl _)
      obtain ⟨N', x', hyx, hN'⟩ := trq_apply hO hM hA hS h' hr hv hv N y hy
      rw [← hA.unique hx (hN' N' (Int.le_refl _))] at hyx
      exact .inr ⟨max m N, x, y, hA _ _ (by omega) _ _ _ hx, hN _ (by omega),
        same_of_trq hU (n - 1) x (tcva_apply (fun _ => tcva_eval hO hM _) ha hv hx)
          (tcva_apply (fun _ => tcva_eval hO hM _) hb hv hy) hxy hyx⟩
    · refine .inl fun m x => ⟨fun h => hx ⟨m, x, h⟩, fun hy => ?_⟩
      obtain ⟨N', x', -, hN'⟩ := trq_apply hO hM hA hS h' hr hv hv m x hy
      exact hx ⟨N', x', hN' N' (Int.le_refl _)⟩
termination_by _ _ n a => (n.toNat, sizeOf a)

/-- A type-checked closure takes arguments that are the same to results that are the same: at both,
it has no value, or it has one at both and these are the same. -/
theorem same_results {Ts : List Ty} {U : Ty} {f : Value} (hf : TCVA A P (.FunctionType Ts U) f)
    (hTs : ∀ T ∈ Ts, SameTy A O P T) (hU : SameTy A O P U) {vs ws : List Value}
    (hv : TCVLA A P Ts vs) (hw : TCVLA A P Ts ws) (h : ∀ n, 0 < n → List.Forall₂ (S n) vs ws) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, S n x y := by
  have hl : TRLq (· = O) P (some (sameLeaf A O P S)) Ts vs ws :=
    trlq_same (fun T hT a _ _ _ => trq_same hO hM hS (hTs T hT) a) (tcvl_tr hv) h hS.zero hv hw
  have hl' : TRLq (· = O) P (some (sameLeaf A O P S)) Ts ws vs := by
    refine trlq_same (fun T hT a _ _ _ => trq_same hO hM hS (hTs T hT) a) (tcvl_tr hw) (fun n hn => ?_)
      hS.zero hw hv
    exact forall₂_symm (fun T hT a _ _ => same_symm hO hM hS (hTs T hT) n a) hv hw (h n hn)
  have hr := tcv_tr (Ws := (· = O)) (l := some (sameLeaf A O P S)) hf
  by_cases hx : ∃ m x, apply O P true m f vs = .Ok x
  · obtain ⟨m, x, hx⟩ := hx
    obtain ⟨N, y, hxy, hN⟩ := trq_apply hO hM hA hS hr hl hv hw m x hx
    obtain ⟨N', x', hyx, hN'⟩ := trq_apply hO hM hA hS hr hl' hw hv N y (hN N (Int.le_refl _))
    rw [← hA.unique hx (hN' N' (Int.le_refl _))] at hyx
    exact .inr ⟨max m N, x, y, hA _ _ (by omega) _ _ _ hx, hN _ (by omega),
      fun n => same_of_trq hO hM hA hS hU n x (tcva_apply (fun _ => tcva_eval hO hM _) hf hv hx)
        (tcva_apply (fun _ => tcva_eval hO hM _) hf hw (hN N (Int.le_refl _))) hxy hyx⟩
  · refine .inl fun m x => ⟨fun h => hx ⟨m, x, h⟩, fun hy => ?_⟩
    obtain ⟨N', x', -, hN'⟩ := trq_apply hO hM hA hS hr hl' hw hv m x hy
    exact hx ⟨N', x', hN' N' (Int.le_refl _)⟩

end
end Inox.Joined
