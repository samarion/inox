/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LeafTcv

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
  fo : ∀ {n T a b}, 0 < n → FoTy P T → valTy (pCs P) (pSs P) T a = true →
    valTy (pCs P) (pSs P) T b = true → (S n a b ↔ canonD a = canonD b)

/-- More fuel keeps the values of applications. -/
def ApplyMono (O : Oracle) (P : Program) : Prop :=
  ∀ n m, n ≤ m → ∀ f vs x, apply O P true n f vs = .Ok x → apply O P true m f vs = .Ok x

theorem ApplyMono.unique {O : Oracle} {P : Program} (h : ApplyMono O P) {n m : Int} {f : Value}
    {vs : List Value} {x y : Value} (hx : apply O P true n f vs = .Ok x)
    (hy : apply O P true m f vs = .Ok y) : x = y := by
  have h1 := h n (max n m) (by omega) _ _ _ hx
  have h2 := h m (max n m) (by omega) _ _ _ hy
  rw [h1] at h2; cases h2; rfl

/-- Types whose values are of type-checked closures exactly where Inox types them. -/
def ArgsTold (O : Oracle) (P : Program) (Ts : List Ty) : Prop :=
  ∀ xs, O.have_types P (.Env [] []) xs Ts = true ↔ TCVL O P Ts xs

/-- Types whose values are told apart by what evaluation finds of them: first-order types, tuples,
and function types of such results. -/
inductive SameTy (O : Oracle) (P : Program) : Ty → Prop where
  | fo {T : Ty} (h : FoTy P T) : SameTy O P T
  | tuple {Ts : List Ty} (h : ∀ T ∈ Ts, SameTy O P T) : SameTy O P (.TupleType Ts)
  | fn {Ts : List Ty} {U : Ty} (hG : ArgsTold O P Ts) (h : SameTy O P U) :
      SameTy O P (.FunctionType Ts U)

/-- Closures of a function type that are the same, as a leaf relation. -/
def sameLeaf (O : Oracle) (P : Program) (S : Int → Value → Value → Prop) :
    List Ty → Ty → Value → Value → Prop :=
  fun Ts U b c => (∀ n, S n b c) ∧ TCV O P (.FunctionType Ts U) b ∧
    TCV O P (.FunctionType Ts U) c ∧ ArgsTold O P Ts ∧ SameTy O P U

section
variable {O : Oracle} {P : Program} {S : Int → Value → Value → Prop}

theorem tcv_closure {Ts : List Ty} {U : Ty} {f : Value} (h : TCV O P (.FunctionType Ts U) f) :
    ∃ ps b e, f = .ClosureV ps b e := by
  cases h with
  | base h => simp [baseV] at h
  | clo => exact ⟨_, _, _, rfl⟩

theorem tcv_valTy {T : Ty} {v : Value} (h : TCV O P T v) : valTy (pCs P) (pSs P) T v = true :=
  tr_valTy (tcv_tr (l := none) h)

theorem trq_sameLeaf {T : Ty} {a b : Value} (h : TRq O P (some (sameLeaf O P S)) T a b) :
    TCV O P T a ∧ TCV O P T b :=
  trq_tcv h ⟨_, rfl, fun _ _ _ _ h => h.2.2.1⟩

theorem trlq_sameLeaf {Ts : List Ty} {xs ys : List Value}
    (h : TRLq O P (some (sameLeaf O P S)) Ts xs ys) : TCVL O P Ts xs ∧ TCVL O P Ts ys :=
  trlq_tcv h ⟨_, rfl, fun _ _ _ _ h => h.2.2.1⟩

variable (hO : O.SoundRest) (hM : CallMono O P) (hA : ApplyMono O P) (hS : SameUpto O P S)
include hO hM hA hS

omit hM hA in
/-- Applications of closures that are the same, to arguments of their types: both have no value, or
both have one and these are the same. -/
theorem same_apply {Ts : List Ty} {U : Ty} {f g : Value} {n : Int} (hn : 0 < n) (h : S n f g)
    (hf : TCV O P (.FunctionType Ts U) f) (hG : ArgsTold O P Ts) {vs : List Value}
    (hv : TCVL O P Ts vs) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m g vs ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m g vs = .Ok y ∧ S (n - 1) x y := by
  obtain ⟨ps, b, e, rfl⟩ := tcv_closure hf
  refine ((hS.clo hn).mp h).2 vs ?_
  rw [tcv_params hO hf]
  exact (hG vs).mpr hv

omit hO hM hA hS in
theorem forall₂_symm {n : Int} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a b, TCV O P T a → TCV O P T b → S n a b → S n b a) →
    TCVL O P Ts xs → TCVL O P Ts ys → List.Forall₂ (S n) xs ys → List.Forall₂ (S n) ys xs
  | _, _, _, _, .nil, .nil, _ => .nil
  | _, _, _, ih, .cons ha ta, .cons hb tb, .cons h t =>
    .cons (ih _ (.head _) _ _ ha hb h) (forall₂_symm (fun T hT => ih T (.tail _ hT)) ta tb t)

omit hO hM hA hS in
theorem forall₂_of_trq {n : Int} {l : Leaf} : ∀ {Ts : List Ty} {xs ys : List Value},
    (∀ T ∈ Ts, ∀ a b, TRq O P l T a b → TRq O P l T b a → S n a b) →
    TRLq O P l Ts xs ys → TRLq O P l Ts ys xs → List.Forall₂ (S n) xs ys
  | [], _, _, _, h, _ => by cases h; exact .nil
  | _ :: _, _, _, ih, h, h' => by
    cases h with | cons h t =>
    cases h' with | cons h' t' =>
    exact .cons (ih _ (.head _) _ _ h h') (forall₂_of_trq (fun T hT => ih T (.tail _ hT)) t t')

omit hO hM hA hS in
theorem trlq_same : ∀ {l : Leaf} {Ts : List Ty} {xs ys zs : List Value},
    (∀ T ∈ Ts, ∀ {a b c : Value}, TRq O P l T a b → (∀ n, S n b c) → TCV O P T c →
      TRq O P l T a c) →
    TRLq O P l Ts xs ys → (∀ n, 0 < n → List.Forall₂ (S n) ys zs) → (∀ {n a b}, n ≤ 0 → S n a b) →
    TCVL O P Ts zs → TRLq O P l Ts xs zs
  | _, _, _, _, _, _, .nil, _, _, hc => by cases hc; exact .nil
  | _, _, _, _, _, ih, .cons h t, hs, h0, hc => by
    cases hc with
    | cons hc tc =>
      refine .cons (ih _ (.head _) h (fun n => ?_) hc) (trlq_same
        (fun T hT => ih T (.tail _ hT)) t (fun n hn => ?_) h0 tc)
      · by_cases hn : 0 < n
        · cases hs n hn with | cons h _ => exact h
        · exact h0 (by omega)
      · cases hs n hn with | cons _ h => exact h

omit hO hM hA in
/-- A value that is the same as a related one is related. -/
theorem trq_same {T : Ty} (hT : SameTy O P T) : ∀ {a b c : Value},
    TRq O P (some (sameLeaf O P S)) T a b → (∀ n, S n b c) → TCV O P T c →
    TRq O P (some (sameLeaf O P S)) T a c := by
  induction hT with
  | fo hT =>
    intro a b c h hs hc
    have h1 := (hS.fo (n := 1) (by omega) hT (tr_valTy_r h) (tcv_valTy hc)).mp (hs 1)
    exact .perm hT (tr_valTy h) (tcv_valTy hc) ((tr_fo h hT).trans h1)
  | @tuple Ts _ ih =>
    intro a b c h0 hs hc
    obtain ⟨xs, ys, rfl, rfl, h⟩ := tr_tuple_cases h0
    obtain ⟨zs, rfl, hz⟩ := tcv_tuple hc
    refine .tuple ?_
    have hs := fun n (hn : 0 < n) => (hS.tuple hn).mp (hs n)
    exact trlq_same (fun T hT => ih T hT) h hs hS.zero hz
  | fn hG hU _ =>
    intro a b c h hs hc
    have hb := trq_sameLeaf h
    exact .comp h ⟨hs, hb.2, hc, hG, hU⟩ (tcv_closure hb.1) (tcv_closure hc)

/-- Closures that are the same give related results at related arguments. -/
theorem sameLeaf_ok : LeafOk O P (some (sameLeaf O P S)) := by
  rintro L hL Ts U b c hbc xs ys hxy n r hr
  cases hL
  obtain ⟨hs, hb, hc, hG, hU⟩ := hbc
  have hy := (trlq_sameLeaf hxy).2
  have hn : ∀ n, 0 < n → ∃ m y, apply O P true m c ys = .Ok y ∧ S (n - 1) r y := fun n hn => by
    rcases same_apply hO hS hn (hs n) hb hG hy with h | ⟨m, x, y, hx, hy, h⟩
    · exact absurd hr (h _ _).1
    · rw [hA.unique hr hx]; exact ⟨m, y, hy, h⟩
  obtain ⟨N, r', hr', -⟩ := hn 1 (by omega)
  refine ⟨N, r', fun m hm => hA _ _ hm _ _ _ hr', fun a ha => ?_⟩
  refine trq_same hS hU ha (fun n => ?_)
    (tcv_apply (fun _ => tcv_eval hO hM _) hc hy hr')
  by_cases h0 : 0 ≤ n
  · obtain ⟨m, y, hy, h⟩ := hn (n + 1) (by omega)
    rw [hA.unique hr' hy]
    simpa using h
  · exact hS.zero (by omega)

/-- Applications of values related with the leaf relation of closures that are the same. -/
theorem trq_apply {Ts : List Ty} {U : Ty} {f g : Value}
    (hfg : TRq O P (some (sameLeaf O P S)) (.FunctionType Ts U) f g) {xs ys : List Value}
    (hxy : TRLq O P (some (sameLeaf O P S)) Ts xs ys) (n : Int) :
    ER (TRq O P (some (sameLeaf O P S)) U) (apply O P true n f xs)
      (fun m => apply O P true m g ys) :=
  tr_apply_leaf (fun _ => tr_congr_leaf hO hM (sameLeaf_ok hO hM hA hS) _)
    (sameLeaf_ok hO hM hA hS) hfg hxy

omit hA in
/-- Values that are the same are so the other way around. -/
theorem same_symm {T : Ty} (hT : SameTy O P T) : ∀ {n : Int} {a b : Value},
    TCV O P T a → TCV O P T b → S n a b → S n b a := by
  induction hT with
  | fo hT =>
    intro n a b ha hb h
    by_cases hn : 0 < n
    · exact (hS.fo hn hT (tcv_valTy hb) (tcv_valTy ha)).mpr
        ((hS.fo hn hT (tcv_valTy ha) (tcv_valTy hb)).mp h).symm
    · exact hS.zero (by omega)
  | @tuple Ts _ ih =>
    intro n a b ha hb h
    by_cases hn : 0 < n
    · obtain ⟨xs, rfl, hx⟩ := tcv_tuple ha
      obtain ⟨ys, rfl, hy⟩ := tcv_tuple hb
      refine (hS.tuple hn).mpr ?_
      have h := (hS.tuple hn).mp h
      exact forall₂_symm (fun T hT _ _ => ih T hT) hx hy h
    · exact hS.zero (by omega)
  | fn hG hU ih =>
    intro n a b ha hb h
    by_cases hn : 0 < n
    · obtain ⟨ps, bd, e, rfl⟩ := tcv_closure hb
      refine (hS.clo hn).mpr ⟨tcv_closure ha, fun vs hv => ?_⟩
      rw [tcv_params hO hb] at hv
      have hv := (hG vs).mp hv
      rcases same_apply hO hS hn h ha hG hv with h | ⟨m, x, y, hx, hy, h⟩
      · exact .inl fun m x => (h m x).symm
      · exact .inr ⟨m, y, x, hy, hx, ih (tcv_apply (fun _ => tcv_eval hO hM _) ha hv hx)
          (tcv_apply (fun _ => tcv_eval hO hM _) hb hv hy) h⟩
    · exact hS.zero (by omega)

/-- Values related both ways are the same. -/
theorem same_of_trq {T : Ty} (hT : SameTy O P T) : ∀ {n : Int} {a b : Value},
    TRq O P (some (sameLeaf O P S)) T a b → TRq O P (some (sameLeaf O P S)) T b a → S n a b := by
  induction hT with
  | fo hT =>
    intro n a b h _
    by_cases hn : 0 < n
    · exact (hS.fo hn hT (tr_valTy h) (tr_valTy_r h)).mpr (tr_fo h hT)
    · exact hS.zero (by omega)
  | @tuple Ts _ ih =>
    intro n a b h0 h0'
    by_cases hn : 0 < n
    · obtain ⟨xs, ys, rfl, rfl, h⟩ := tr_tuple_cases h0
      obtain ⟨_, _, e1, e2, h'⟩ := tr_tuple_cases h0'
      cases e1; cases e2
      refine (hS.tuple hn).mpr ?_
      exact forall₂_of_trq (fun T hT _ _ => ih T hT) h h'
    · exact hS.zero (by omega)
  | fn hG hU ih =>
    intro n a b h h'
    by_cases hn : 0 < n
    · obtain ⟨ha, hb⟩ := trq_sameLeaf h
      obtain ⟨ps, bd, e, rfl⟩ := tcv_closure ha
      refine (hS.clo hn).mpr ⟨tcv_closure hb, fun vs hv => ?_⟩
      rw [tcv_params hO ha] at hv
      have hr := tcvl_tr (l := some (sameLeaf O P S)) ((hG vs).mp hv)
      by_cases hx : ∃ m x, apply O P true m (.ClosureV ps bd e) vs = .Ok x
      · obtain ⟨m, x, hx⟩ := hx
        obtain ⟨N, y, hxy, hN⟩ := trq_apply hO hM hA hS h hr m x hx
        have hy := hN N (Int.le_refl _)
        obtain ⟨N', x', hyx, hN'⟩ := trq_apply hO hM hA hS h' hr N y hy
        rw [← hA.unique hx (hN' N' (Int.le_refl _))] at hyx
        refine .inr ⟨max m N, x, y, hA _ _ (by omega) _ _ _ hx, hN _ (by omega), ih hxy hyx⟩
      · refine .inl fun m x => ⟨fun h => hx ⟨m, x, h⟩, fun hy => ?_⟩
        obtain ⟨N', x', -, hN'⟩ := trq_apply hO hM hA hS h' hr m x hy
        exact hx ⟨N', x', hN' N' (Int.le_refl _)⟩
    · exact hS.zero (by omega)

/-- A type-checked closure takes arguments that are the same to results that are the same: at both,
it has no value, or it has one at both and these are the same. -/
theorem same_results {Ts : List Ty} {U : Ty} {f : Value} (hf : TCV O P (.FunctionType Ts U) f)
    (hTs : ∀ T ∈ Ts, SameTy O P T) (hU : SameTy O P U) {vs ws : List Value}
    (hv : TCVL O P Ts vs) (hw : TCVL O P Ts ws) (h : ∀ n, 0 < n → List.Forall₂ (S n) vs ws) :
    (∀ m x, apply O P true m f vs ≠ .Ok x ∧ apply O P true m f ws ≠ .Ok x) ∨
      ∃ m x y, apply O P true m f vs = .Ok x ∧ apply O P true m f ws = .Ok y ∧ ∀ n, S n x y := by
  have hl : TRLq O P (some (sameLeaf O P S)) Ts vs ws :=
    trlq_same (fun T hT => trq_same hS (hTs T hT)) (tcvl_tr hv) h hS.zero hw
  have hl' : TRLq O P (some (sameLeaf O P S)) Ts ws vs := by
    refine trlq_same (fun T hT => trq_same hS (hTs T hT)) (tcvl_tr hw) (fun n hn => ?_)
      hS.zero hv
    exact forall₂_symm (fun T hT _ _ => same_symm hO hM hS (hTs T hT)) hv hw (h n hn)
  have hr := tcv_tr (l := some (sameLeaf O P S)) hf
  by_cases hx : ∃ m x, apply O P true m f vs = .Ok x
  · obtain ⟨m, x, hx⟩ := hx
    obtain ⟨N, y, hxy, hN⟩ := trq_apply hO hM hA hS hr hl m x hx
    obtain ⟨N', x', hyx, hN'⟩ := trq_apply hO hM hA hS hr hl' N y (hN N (Int.le_refl _))
    rw [← hA.unique hx (hN' N' (Int.le_refl _))] at hyx
    exact .inr ⟨max m N, x, y, hA _ _ (by omega) _ _ _ hx, hN _ (by omega),
      fun n => same_of_trq hO hM hA hS hU hxy hyx⟩
  · refine .inl fun m x => ⟨fun h => hx ⟨m, x, h⟩, fun hy => ?_⟩
    obtain ⟨N', x', -, hN'⟩ := trq_apply hO hM hA hS hr hl' m x hy
    exact hx ⟨N', x', hN' N' (Int.le_refl _)⟩

end
end Inox.Joined
