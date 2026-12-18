/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.LamTy
import Inox.QaFree

namespace Inox.Joined

set_option linter.unusedSectionVars false
variable [Inox.Bridge.FunTyping]

open Inox.Semantics Inox.Lowered Inox.QaFree
open Inox.Simplified (OfTy)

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

/-- A closure of a lambda of integer and Boolean parameters whose body reads no answers and is
lowered, in a signature whose lowering is sound (`hEval`), to an integer or a Boolean, has results
of that type. -/
theorem funPlain_lowered {O : Oracle} (hO : O.Sound) {R : InputRead} {S : LSig} {G : Graph}
    {P : Program} {C : Codes} {Cd : Id → Value → Prop} {F : List Id}
    (hP : QaProg (F.contains ·) R.program)
    (hEval : ∀ {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}, Lowers S [] Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' →
        env_types env = [] → ∀ (fuel : Int) (v : Value),
          feval noGraph O R.program fuel env e = .Ok v → Has S.kinds Cd k v)
    {Ts : List Ty} {U : Ty} {ps : List Param} {b b' : Expr} {vs : List Binding}
    (hpe : erase_all (O.resolve_all [] (param_types ps)) = erase_all Ts)
    (hTs : ∀ T ∈ Ts, intOrBool T = true) (hU : intOrBool (baseTy U) = true)
    (hnd : (param_ids ps).Nodup) (hlen : (param_ids ps).length = Ts.length)
    (hq : qaFree (F.contains ·) b = true)
    (hlow : Lowers S [] (paramsCtx (param_ids ps) (param_ids ps) (Ts.map ibK)) b b'
      (ibK (baseTy U))) :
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
    obtain ⟨bs', -, hl⟩ := bind_lowered hnd hl' hl' hHas hVK hbs
    have hE0 := envOk_params (G := G) (O := O) (P := P) (tys := []) (tys' := []) hl 0
    have hE : EnvOk G O P S.ctors C S.kinds Cd 0
        (paramsCtx (param_ids ps) (param_ids ps) (Ts.map ibK))
        (.Env [] (append_env bs vs)) (.Env [] bs') := by
      intro x y k hx
      obtain ⟨v, h1, h2⟩ := hE0 x y k hx
      refine ⟨v, ?_, h2⟩
      have hxm : x ∈ param_ids ps := by
        simp only [paramsCtx] at hx
        exact mem_of_zip_lookup hx
      simp only [env_vars] at h1 ⊢
      rw [Inox.Closures.lookup_append _ _ hbs, if_pos hxm]
      exact h1
    have hk := hEval hlow 0 _ _ hE rfl _ r hf
    have hpv := has_ibK hU hk
    refine ⟨ofTy_of_ibv hpv, fun _ => ?_⟩
    cases U <;> simp_all [FunInner, baseTy, IBV]
  · cases hf
  · cases hf

end Inox.Joined
