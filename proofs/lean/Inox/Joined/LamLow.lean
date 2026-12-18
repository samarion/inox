/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTy
import Inox.QaFree

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Lowered Inox.QaFree
open Inox.Simplified (OfTy)
open Inox.Encoded (FunIn)

/-!
## Lambdas typed by the lowering of their bodies

A lambda of integer and Boolean parameters whose body reads no answers (`qaFree`) and is lowered,
in a signature `S` without lambdas, to an integer or a Boolean, has results of that type: with any
answers its applications are those of the evaluator of the proofs (`fapply_of_qaFree`), whose
results the lowering's soundness gives the kind of the lowering (`funPlain_lowered`). The
soundness of the lowering in `S` is taken as the hypothesis `hEval`, which `lowers_eval0` gives.
-/

/-- The kind of the integer or the Boolean type. -/
def ibK : Ty → LK
  | .BooleanType => .bool
  | _ => .int

theorem has_ibK {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {U : Ty} {v : Value} (hU : intOrBool U = true) (h : Has T Cd (ibK U) v) : IBV U v := by
  cases U <;> simp [intOrBool] at hU <;> simp only [ibK] at h <;> cases h <;> trivial

theorem ibv_has {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} {U : Ty} {v : Value} (hU : intOrBool U = true)
    (h : IBV U v) : Has T Cd (ibK U) v ∧ VK K C (ibK U) v v := by
  cases U <;> simp [intOrBool] at hU <;> cases v <;> simp [IBV] at h <;>
    exact ⟨by first | exact .int _ | exact .bool _, .prim rfl⟩

theorem ibvs_has {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {K : Id → Option Id} {C : Codes} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ U ∈ Ts, intOrBool U = true) → List.Forall₂ IBV Ts xs →
      Has T Cd (.tuple (Ts.map ibK)) (.TupleV xs) ∧ VKs K C (Ts.map ibK) xs xs
  | [], [], _, _ => ⟨.tupleNil, trivial⟩
  | U :: Ts, x :: xs, hT, .cons h hs => by
    obtain ⟨h1, h2⟩ := ibv_has (T := T) (Cd := Cd) (K := K) (C := C) (hT U List.mem_cons_self) h
    obtain ⟨h3, h4⟩ := ibvs_has (T := T) (Cd := Cd) (K := K) (C := C)
      (fun V hV => hT V (List.mem_cons_of_mem _ hV)) hs
    exact ⟨.tupleCons h1 h3, h2, h4⟩

theorem ibvs_of_args {O : Oracle} {R : InputRead} : ∀ {Ts : List Ty} {xs : List Value},
    (∀ T ∈ Ts, intOrBool T = true) → List.Forall₂ (ArgOf O R) xs Ts → List.Forall₂ IBV Ts xs
  | [], [], _, _ => .nil
  | T :: Ts, x :: xs, hT, .cons h hs =>
    .cons (by
        have hT1 := hT T List.mem_cons_self
        cases T <;> simp [intOrBool] at hT1 <;> cases h.1 <;> trivial)
      (ibvs_of_args (fun U hU => hT U (List.mem_cons_of_mem _ hU)) hs)

theorem mem_of_zip_lookup {α β : Type} : ∀ {xs : List Id} {ys : List α} {x : Id}
    {f : α → β} {o : β}, ((xs.zip ys).lookup x).map f = some o → x ∈ xs
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h
  | z :: zs, y :: ys, x, f, o, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    by_cases hxz : x = z
    · subst hxz; exact List.mem_cons_self
    · rw [show (x == z) = false from by simpa using hxz] at h
      exact List.mem_cons_of_mem _ (mem_of_zip_lookup h)

theorem zip_lookup_some {α : Type} : ∀ {xs : List Id} {ys : List α} {x : Id},
    x ∈ xs → xs.length = ys.length → ∃ y, (xs.zip ys).lookup x = some y
  | [], _, _, h, _ => by cases h
  | _ :: _, [], _, _, h => by simp at h
  | z :: zs, y :: ys, x, h, hl => by
    simp only [List.zip_cons_cons, List.lookup_cons]
    by_cases hxz : x = z
    · subst hxz; exact ⟨y, by simp⟩
    · rw [show (x == z) = false from by simpa using hxz]
      exact zip_lookup_some ((List.mem_cons.mp h).resolve_left hxz) (by simpa using hl)

/-- The context of the body of a lambda whose parameters `ps` are of the kinds `ks`, which
captures the variables of `Γc` of integer and Boolean types, as themselves. -/
def lowCtx (ps : List Id) (ks : List LK) (Γc : List (Id × Ty)) : Id → Option (Expr × LK) :=
  fun x => match paramsCtx ps ps ks x with
    | some e => some e
    | none => (Γc.lookup x).map fun T => (.Variable x, ibK T)

/-- A closure of a lambda of integer and Boolean parameters, which captures values of integer and
Boolean types (`hCap`), whose body reads no answers and is lowered, in a signature whose lowering
is sound (`hEval`), to an integer or a Boolean, has results of that type. -/
theorem funPlain_lowered {O : Oracle} (hO : O.Sound) {R : InputRead} {S : LSig} {G : Graph}
    {P : Program} {C : Codes} {Cd : Id → Value → Prop} {F : List Id}
    (hP : QaProg (F.contains ·) R.program)
    (hEval : ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers S [] Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
        env_types env = [] → ∀ (fuel : Int) (v : Value),
          feval noGraph O R.program fuel env e = .Ok v → Has S.kinds Cd k v)
    {Ts : List Ty} {U : Ty} {ps : List Param} {b b' : Expr} {vs : List Binding}
    {Γc : List (Id × Ty)}
    (hpe : erase_all (O.resolve_all [] (param_types ps)) = erase_all Ts)
    (hTs : ∀ T ∈ Ts, intOrBool T = true) (hU : intOrBool (baseTy U) = true)
    (hnd : (param_ids ps).Nodup) (hlen : (param_ids ps).length = Ts.length)
    (hCap : ∀ x T, Γc.lookup x = some T → intOrBool T = true ∧
      ∃ w, lookup_var vs x = .Ok w ∧ IBV T w)
    (hq : qaFree (F.contains ·) b = true)
    (hlow : Lowers S [] (lowCtx (param_ids ps) (Ts.map ibK) Γc) b b' (ibK (baseTy U))) :
    FunPlain O R (.FunctionType Ts U) (.ClosureV ps b (.Env [] vs)) := by
  refine ⟨⟨ps, b, _, rfl, by simpa only [env_types] using hpe⟩, fun xs hxs qa hqa m r hr => ?_⟩
  have hf := fapply_of_qaFree hO hP hq hr
  rw [fapplyA] at hf
  split at hf
  · cases hf
  split at hf
  · rename_i bs hbs
    have hib := ibvs_of_args hTs hxs
    obtain ⟨hHas, hVK⟩ := ibvs_has (T := S.kinds) (Cd := Cd) (K := S.ctors) (C := C) hTs hib
    have hl' : (param_ids ps).length = (Ts.map ibK).length := by rw [List.length_map]; exact hlen
    obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl' hl' hHas hVK hbs
    have hE0 := envOk_params (G := G) (O := O) (P := P) (tys := []) (tys' := []) hl 0
    have hE : EnvOk G O P S.ctors C S.kinds Cd 0 (lowCtx (param_ids ps) (Ts.map ibK) Γc)
        (.Env [] (append_env bs vs)) (.Env [] (append_env bs' vs)) := by
      intro x y k hx
      simp only [lowCtx] at hx
      split at hx
      · next e he =>
        cases hx
        obtain ⟨v, h1, h2, v', h3, h4⟩ := hE0 x _ k he
        have hxm : x ∈ param_ids ps := by
          simp only [paramsCtx] at he
          exact mem_of_zip_lookup he
        refine ⟨v, ?_, h2, v', h3, fun fuel hB => ?_⟩
        · simp only [env_vars] at h1 ⊢
          rw [Inox.Closures.lookup_append _ _ hbs, if_pos hxm]
          exact h1
        · have h5 := h4 fuel hB
          -- the lowered parameters are read in `bs'`, which the values of the captured variables
          -- extend
          simp only [paramsCtx, Option.map_eq_some_iff] at he
          obtain ⟨⟨y0, k0⟩, hl0, he0⟩ := he
          have hym : y0 ∈ param_ids ps := by
            have := List.of_mem_zip (Inox.Lowered.mem_of_lookup hl0)
            exact (List.of_mem_zip this.2).1
          revert h5
          cases k0 <;> simp only [paramEntry, Prod.mk.injEq] at he0 <;> obtain ⟨rfl, rfl⟩ := he0 <;>
            simp only [fevalA, env_vars] <;>
            rw [Inox.Closures.lookup_append _ _ hbs', if_pos hym] <;> exact id
      · next hn =>
        simp only [Option.map_eq_some_iff] at hx
        obtain ⟨T, hT, he⟩ := hx
        cases he
        obtain ⟨hTi, w, hw, hiw⟩ := hCap x T hT
        have hxm : x ∉ param_ids ps := by
          intro hm
          obtain ⟨y, hy⟩ := zip_lookup_some (ys := (param_ids ps).zip (Ts.map ibK)) hm
            (by simp [hl'])
          simp [paramsCtx, hy] at hn
        obtain ⟨hH, hK⟩ := ibv_has (T := S.kinds) (Cd := Cd) (K := S.ctors) (C := C) hTi hiw
        refine ⟨w, ?_, hH, w, hK, fun fuel _ => ?_⟩
        · simp only [env_vars]
          rw [Inox.Closures.lookup_append _ _ hbs, if_neg hxm]
          exact hw
        · simp only [fevalA, env_vars]
          rw [Inox.Closures.lookup_append _ _ hbs', if_neg hxm]
          exact hw
    have hk := hEval hlow 0 _ _ hE rfl _ r hf
    have hpv := has_ibK hU hk
    refine ⟨ofTy_of_ibv hpv, fun _ => ?_⟩
    cases U <;> simp_all [FunInner, baseTy, IBV]
  · cases hf
  · cases hf

/-- The signature of the bodies of lambdas of rank 1: those of `S` without applications of
function values, lambdas, uninterpreted functions or assumed refinements of results, and only
the functions of `F`, whose bodies read no answers. -/
def rank1 (S : LSig) (F : List Id) : LSig :=
  { S with
    funs := fun f => if F.contains f then S.funs f else none
    apps := fun _ => none, unints := fun _ => none, unintsT := fun _ => none,
    lams := fun _ => none, lamsC := fun _ => none, urefs := [], rfuns := fun _ => none }

theorem ctors_rank1 {Ps P : Program} {S : LSig} (F : List Id) (h : Ctors Ps P S) :
    Ctors Ps P (rank1 S F) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- The lowering of the bodies of lambdas of rank 1 is sound where that of `S` is, given that the
functions of `F` are lowered in `rank1 S F`. -/
theorem eval_rank1 {O : Oracle} (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW)
    {G : Graph} {Ps P : Program} {S : LSig} {F : List Id} {C : Codes} {Cd : Id → Value → Prop}
    (hF : Funs Ps P (rank1 S F)) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hMerge : MapsOk G O P S) (hPart : partialFns Ps = true → S.isPartial = true)
    (hS0 : S.tenv = [])
    {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK} (h : Lowers (rank1 S F) [] Γ e e' k)
    (B : Int) (env env' : Env)
    (hE : EnvOk G O P (rank1 S F).ctors C (rank1 S F).kinds Cd B Γ env env')
    (hT : env_types env = []) (fuel : Int) (v : Value)
    (hv : feval noGraph O Ps fuel env e = .Ok v) : Has (rank1 S F).kinds Cd k v :=
  (lowers_eval0 hO hTW hF (ctors_rank1 F hC)
    (fun f g ks k hf => by
      simp only [rank1] at hf
      split at hf
      · exact hG f g ks k hf
      · cases hf)
    (fun _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ h => by cases h) hInl
    (fun _ _ _ _ h => by simp [rank1] at h) hMerge (fun h => absurd rfl h)
    (.inl fun _ => ⟨rfl, rfl⟩)
    (fun hp => ⟨hPart hp, fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h),
      fun _ _ _ _ h => (by cases h)⟩) hS0 fuel.toNat h B env env' hE (.inl hT) fuel
    (by omega) v hv).1

end Inox.Joined
