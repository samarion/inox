/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.RefTypes
import Inox.PairTyping
import Inox.EncodesMove

/-!
# The arguments of functions whose parameters have refinements

The parameters of a function may be of refined types, such as `{x : Int | 0 ≤ x}`, or of bags, sets, maps
and tuples of these. A typed argument of the encoding of the function relates to a typed argument of the
function (`TypedAlike`), and it is also of the type without its refinements, where the encoded program admits
the function (`refArg_alike`).
-/

namespace Inox.Encoded
open Inox.Semantics Inox.SetOps Inox.Bags Inox.Typing

/-- The type `t` of a parameter, what the encoder makes of it, and the kind of its values: a type of
`ParamKind` without refinements, one that refines such types by predicates of the signature, or a type of
tuples, bags, sets or maps of these. -/
inductive RefArg (S : Sig) (N : Names) (Te : Nat → Ty → Prop) : Ty → Ty → Kind → Prop
  | base {t : Ty} {k : Kind} (he : erase t = t) (h : ParamKind S N Te t (encTy N t) k) :
      RefArg S N Te t (encTy N t) k
  | refine {t t' : Ty} {k : Kind} {x : Id} {p p' : Expr} (h : RefArg S N Te t t' k)
      (hp : S.refine Te k x p p') : RefArg S N Te (.RefinementType x t p) (.RefinementType x t' p') k
  | tupleNil : RefArg S N Te (.TupleType []) (.TupleType []) (.tuple [])
  | tupleCons {t t' : Ty} {ts ts' : List Ty} {k : Kind} {ks : List Kind} (h : RefArg S N Te t t' k)
      (hr : RefArg S N Te (.TupleType ts) (.TupleType ts') (.tuple ks)) :
      RefArg S N Te (.TupleType (t :: ts)) (.TupleType (t' :: ts')) (.tuple (k :: ks))
  | bag {i : Nat} {A A' : Ty} {k : Kind} (h : RefArg S N Te A A' k) (hk : BagKind S i k)
      (hT : Te i (erase A)) : RefArg S N Te (.BagType A) (.ADTType N.wbag [A']) (.bag i)
  | set {A A' : Ty} {k : Kind} (h : RefArg S N Te A A' k) (hk : Fo S k) (hn : noBag N (erase A) = true) :
      RefArg S N Te (.SetType A) (.SetType A') (.set k)
  | map {A A' B B' : Ty} {kk kv : Kind} (h : RefArg S N Te A A' kk) (h' : RefArg S N Te B B' kv)
      (hk : Fo S kk) (hn : noBag N (erase A) = true) (hm : noBag N (erase B) = true) :
      RefArg S N Te (.MapType A B) (.MapType A' B') (.map kk kv)

/-- The parameters of a signature are those of one with more elements and functions. -/
theorem RefArg.move {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {ek : Nat → Kind}
    {fa : Id → List Ty → Option (List Kind × Kind)} {ta : Id → List Ty → Bool} {qt : Nat → Bool}
    {fu : Id → List Nat → Option (List Kind × Kind)} {fl tot : Id → List Nat → Bool}
    (hX : S.Extends ek fa ta qt fu fl tot) {t t' : Ty} {k : Kind} (h : RefArg S N Te t t' k) :
    RefArg (S.withElems ek fa ta qt fu fl tot) N Te t t' k := by
  induction h with
  | base he h => exact .base he (h.move hX)
  | refine _ hp ih => exact .refine ih hp
  | tupleNil => exact .tupleNil
  | tupleCons _ _ ih ihr => exact .tupleCons ih ihr
  | bag _ hk hT ih => exact .bag ih (hX.bag _ _ hk) hT
  | set _ hk hn ih => exact .set ih hk hn
  | map _ _ hk hn hm ih ih' => exact .map ih ih' hk hn hm

/-- The encoder makes of a type without its refinements what it makes of the type, without these. -/
theorem RefArg.erased {S : Sig} {N : Names} {Te : Nat → Ty → Prop} {t t' : Ty} {k : Kind}
    (h : RefArg S N Te t t' k) : erase t' = encTy N (erase t) := by
  induction h with
  | base he _ => rw [erase_enc, he]
  | refine _ _ ih => simpa only [erase] using ih
  | tupleNil => simp only [erase, erase_all, encTy, encTys]
  | tupleCons _ _ ih ihr =>
    simp only [erase, encTy, Ty.TupleType.injEq] at ihr
    simp only [erase, erase_all, encTy, encTys, ih, ihr]
  | bag _ _ _ ih => simp only [erase, erase_all, encTy, ih]
  | set _ _ _ ih => simp only [erase, encTy, ih]
  | map _ _ _ _ _ ih ih' => simp only [erase, encTy, ih, ih']

/-- The elements of a tree make its keys. -/
theorem _root_.Inox.Bags.Tree.shape {N : Names} {K : Value → Prop} {t : Value} (h : Tree N K t) : ∃ d ks, Shape N K t d ks := by
  induction h with
  | leaf tps => exact ⟨_, _, .leaf tps⟩
  | elem tps v n hv _ => exact ⟨_, _, .elem tps v n hv⟩
  | node tps op a b _ _ ha hb =>
    obtain ⟨_, _, ha⟩ := ha
    obtain ⟨_, _, hb⟩ := hb
    exact ⟨_, _, .node tps op a b _ _ _ _ ha hb⟩

variable {O : Oracle} {Ps P : Program} {N : Names} {R : Nat → Value → Value → Prop}
  {E : Nat → Value → Value → Bool} {T0 : Nat → Ty} {S : Sig} {inv bi eq b1 b2 : Id}

/-- The values of a type of `RefArg` and those of its encoding are typed alike, and so are those of the type
without its refinements, of which those of the encoding are. -/
theorem refArg_alike (hB : Base O Ps P N R E T0 S inv bi eq b1 b2) (hSo : S.Ok)
    (hC : Inox.CallPred.Same S.calls Ps P) {Te : Nat → Ty → Prop} (hT : TysAt O N S.quant Te T0 [] [])
    {t t' : Ty} {k : Kind} (h : RefArg S N Te t t' k) :
    TypedAlike O Ps P N R E T0 S [] [] t t' k ∧
      TypedAlike O Ps P N R E T0 S [] [] (erase t) (encTy N (erase t)) k ∧
      ∀ vars v', O.has_type P (.Env [] vars) v' t' = true →
        O.has_type P (.Env [] vars) v' (encTy N (erase t)) = true := by
  have hO := hB.sound
  have r0 := Inox.Bridge.resolve_empty hO
  have rs0 := Inox.Bridge.resolve_all_empty hO
  induction h with
  | base he h =>
    have h := param_alike hB hSo hC hT h
    rw [he]
    exact ⟨h, h, fun _ _ h => h⟩
  | @refine t t' k x p p' h hp ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have ha := refine_alike hO h1 (hB.refined _ _ _ _ _ hp _ _ hT)
    simp only [erase]
    refine ⟨ha, h2, fun vars v' hv => h3 vars v' ?_⟩
    rw [hO.has_type _ _ _ _ (ha.wfP vars v')] at hv
    cases v' <;> simp only [Bool.and_eq_true] at hv <;> exact hv.1
  | tupleNil =>
    have h := nil_alike (O := O) (Ps := Ps) (P := P) (N := N) (R := R) (E := E) (T0 := T0) (S := S) hO
      (tys := []) (tys' := [])
    simp only [erase, erase_all, encTy, encTys]
    exact ⟨h, h, fun _ _ h => h⟩
  | tupleCons _ _ ih ihr =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := ihr
    simp only [erase, encTy] at g2 g3
    simp only [erase, erase_all, encTy, encTys]
    refine ⟨cons_alike hO h1 g1, cons_alike hO h2 g2, fun vars v' hv => ?_⟩
    obtain ⟨u, us, rfl, e1, e2⟩ := (tuple_iff hO (fun x _ => h1.wfP vars x) fun x _ => g1.wfP vars x).1 hv
    exact (tuple_iff hO (fun x _ => h2.wfP vars x) fun x _ => g2.wfP vars x).2
      ⟨_, _, rfl, h3 vars _ e1, g3 vars _ e2⟩
  | @bag i A A' k h hk hi ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have eS : erase A = T0 i := by have := hT.1 i _ hi; rwa [r0, erase_erase] at this
    have eP : erase_all (O.resolve_all [] [A']) = [encTy N (T0 i)] := by
      rw [rs0]; simp only [erase_all, h.erased, eS]
    have eP2 : erase_all (O.resolve_all [] [encTy N (erase A)]) = [encTy N (T0 i)] := by
      rw [rs0]; simp only [erase_all, erase_enc, eS, hB.erased]
    simp only [erase, encTy]
    refine ⟨bag_alike hB.toBaseCore h1 hk (by rw [r0]; exact eS) eP,
      bag_alike hB.toBaseCore h2 hk (by rw [r0, erase_erase]; exact eS) eP2, fun vars v' hv => ?_⟩
    obtain ⟨c, args, rfl, -, ht, hto⟩ := wrap_of_typed hO hB.typing hB.names hB.bags hB.sort hB.onlyTrees
      hB.wrap hB.onlyWrap hv
    have hto := hto _ eP
    rw [eP] at ht hto ⊢
    obtain ⟨d, ks, sh⟩ := ht.shape
    exact hO.det (has_type_wrap hO hB.names hB.bags hB.sort hB.wrap eP2 hto
      (shape_of sh fun k' hk' => hO.det_true (h2.wfP [] k') (h3 [] k' (shape_keys sh k' hk'))) vars)
  | @set A A' k h hk hn ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [erase, encTy]
    refine ⟨set_alike hB.toBaseCore h1 hk (by rw [r0, r0]; exact ⟨h.erased, hn⟩),
      set_alike hB.toBaseCore h2 hk (by rw [r0, r0, erase_enc, erase_erase]; exact ⟨rfl, hn⟩),
      fun vars v' hv => ?_⟩
    obtain ⟨b, xs, rfl, hb, hx, hd⟩ := (set_iff hO fun x _ => h1.wfP vars x).1 hv
    refine (set_iff hO fun x _ => h2.wfP vars x).2 ⟨b, xs, rfl, ?_, fun x hm => h3 vars x (hx x hm), hd⟩
    simp only [env_types, r0] at hb ⊢
    rw [hb, h.erased, erase_enc, erase_erase]
  | @map A A' B B' kk kv h h' hk hn hm ih ih' =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨g1, g2, g3⟩ := ih'
    simp only [erase, encTy]
    refine ⟨map_alike hB.toBaseCore h1 g1 hk (by rw [r0, r0]; exact ⟨h.erased, hn⟩)
        (by rw [r0, r0]; exact ⟨h'.erased, hm⟩),
      map_alike hB.toBaseCore h2 g2 hk (by rw [r0, r0, erase_enc, erase_erase]; exact ⟨rfl, hn⟩)
        (by rw [r0, r0, erase_enc, erase_erase]; exact ⟨rfl, hm⟩), fun vars v' hv => ?_⟩
    obtain ⟨kt, vt, xs, d, rfl, hb, hc, hdt, hx, hd⟩ :=
      (map_iff hO (fun x _ => h1.wfP vars x) fun x _ => g1.wfP vars x).1 hv
    refine (map_iff hO (fun x _ => h2.wfP vars x) fun x _ => g2.wfP vars x).2
      ⟨kt, vt, xs, d, rfl, ?_, ?_, g3 vars _ hdt, fun k w hm => ⟨h3 vars _ (hx k w hm).1, g3 vars _ (hx k w hm).2⟩, hd⟩
    · simp only [env_types, r0] at hb ⊢
      rw [hb, h.erased, erase_enc, erase_erase]
    · simp only [env_types, r0] at hc ⊢
      rw [hc, h'.erased, erase_enc, erase_erase]

end Inox.Encoded
