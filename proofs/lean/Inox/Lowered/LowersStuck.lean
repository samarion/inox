/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.LowersBoth
import Inox.Lowered.Total

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

section Evaluation
variable {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig}

/-- The conclusion of `lowers_stuck` is false of the relation without its restrictions to partial
functions (`LSig.isPartial`), whatever the programs, the graph, the assignment and the signature: a
let whose variable the lowering drops (`Lowers.letDrop`) gets stuck on its value, which the
expression that it is lowered to never evaluates. The same goes for every rule that drops or
replaces an operand that can get stuck: an error lowered to a value (`Lowers.error`), a component of
a constructed tuple selected while another one gets stuck (`Lowers.tupleSel`), the arguments of an
inlined call or a beta-reduced application that its body doesn't read (`Lowers.inline`,
`Lowers.inlineAt`, `Lowers.beta`, `Lowers.betaInl`), arithmetic on a function value, which is
lowered to its code, a number (`Lowers.plus`), and the sum `a + 0` of a value `a` that isn't a
number (`Lowers.plusZeroId`). -/
theorem not_lowers_stuck {A : Asm} {C : Codes} {Cd : Id → Value → Prop} (x : Id)
    (hS : S.isPartial = false) :
    ¬ ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n →
          fevalA A noGraph O Ps fuel env e = .Stuck →
            ∃ m : Int, feval G O P m env' e' = .Stuck := by
  intro h
  obtain ⟨m, hm⟩ := h 0 (Θ := []) (Γ := fun _ => none)
    (Lowers.letDrop (x := x) (a := .Error) (Lowers.int 0) fun h => by
      simp [LSig.at, hS] at h) 0 (.Env [] []) (.Env [] [])
    (fun _ _ _ hx => by simp at hx) (tyOk_nil _ _) 0 (Int.le_refl _)
    (by rw [fevalA]; simp only [fevalA])
  rw [fevalA] at hm
  cases hm

/-- What `lowers_stuck` says gets stuck: the lowered expression without the signed views of
bit-vectors at its head and at the head of its branches, since the rules that strip those views
(`Lowers.toUnsigned`, `Lowers.eqSigned`, `Lowers.sbvOf`) need the bits to get stuck. -/
def peel : Expr → Expr
  | .BVUnsignedToSigned a => peel a
  | .IfExpr c a b => .IfExpr c (peel a) (peel b)
  | e => e

/-- `peel`, at any kind. -/
def peelK (_ : LK) (e : Expr) : Expr := peel e

theorem peel_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : fevalA A G O P fuel env (peel e) = .Stuck) : fevalA A G O P fuel env e = .Stuck := by
  cases e with
  | BVUnsignedToSigned a =>
    simp only [peel] at h
    rw [fevalA, peel_stuck h]
  | IfExpr c a b =>
    simp only [peel] at h
    rw [fevalA] at h ⊢
    cases hr : feval_boolA A G O P fuel env c with
    | Ok r =>
      simp only [hr] at h ⊢
      cases r
      · simp only [Bool.false_eq_true, dite_false] at h ⊢; exact peel_stuck h
      · simp only [dite_true] at h ⊢; exact peel_stuck h
    | Stuck => rfl
    | OutOfFuel => simp only [hr] at h; cases h
  | _ => exact h

theorem peel_lets {b : Expr} (hb : peel b = b) :
    ∀ (xs : List Id) (es : List Expr), peel (lets xs es b) = lets xs es b
  | _ :: _, _ :: _ => by simp only [lets, peel]
  | [], _ => by simpa [lets] using hb
  | _ :: _, [] => by simpa [lets] using hb

theorem peelK_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {k : LK} {e : Expr} (h : fevalA A G O P fuel env (peelK k e) = .Stuck) :
    fevalA A G O P fuel env e = .Stuck := peel_stuck h

theorem has_isPrim_opK {S : LSig} {Θ : List (Id × Ty)} (hSP : S.isPartial = true)
    {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {v : Value}
    (h : Has T Cd (opK (S.at Θ)) v) : IsPrim v = true := by
  have he : opK (S.at Θ) = .prim := by simp [opK, LSig.at, hSP]
  rw [he] at h; cases h; assumption

theorem has_isPrim_int {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {v : Value} (h : Has T Cd .int v) : IsPrim v = true := by cases h; rfl

theorem has_isPrim_prim {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {v : Value} (h : Has T Cd .prim v) : IsPrim v = true := by cases h; assumption

theorem has_isPrim_real {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {v : Value} (h : Has T Cd .real v) : IsPrim v = true := by cases h; rfl

theorem has_isPrim_bool {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {v : Value} (h : Has T Cd .bool v) : IsPrim v = true := by cases h; rfl

theorem peel_bin (o : BvBin) (a b : Expr) : peel (o.e a b) = o.e a b := by cases o <;> rfl

theorem peel_un (o : BvUn) (a : Expr) : peel (o.e a) = o.e a := by cases o <;> rfl

/-- A Boolean read of an operand lowered at `.any` has the result of that of the input, where its
value relates to the lowered one and it gets stuck where the input does: the value of a type
other than the Booleans relates only to values of types other than the Booleans. -/
theorem bool_same {A : Asm} {G : Graph} {O : Oracle} {Ps P : Program} {K : Id → Option Id}
    {C : Codes} {fuel : Int} {env env' : Env} {c c' : Expr}
    (hok : ∀ v, fevalA A noGraph O Ps fuel env c = .Ok v →
      ∃ v', VR K C v v' ∧ ∃ B, ∀ f, B ≤ f → feval G O P f env' c' = .Ok v')
    (hst : fevalA A noGraph O Ps fuel env c = .Stuck →
      ∃ m, ∀ f, m ≤ f → feval G O P f env' c' = .Stuck)
    {r : Result Bool} (h : feval_boolA A noGraph O Ps fuel env c = r) (hr : r ≠ .OutOfFuel) :
    ∃ m, ∀ f, m ≤ f → feval_bool G O P f env' c' = r := by
  rw [feval_boolA] at h
  cases hc : fevalA A noGraph O Ps fuel env c with
  | Ok v =>
    rw [hc] at h
    obtain ⟨v', hv, B, e⟩ := hok v hc
    refine ⟨B, fun f hf => ?_⟩
    rw [feval_boolA, e f hf, ← h]
    cases hv <;> rfl
  | Stuck =>
    rw [hc] at h; subst h
    obtain ⟨m, hm⟩ := hst hc
    exact ⟨m, fun f hf => by rw [feval_boolA, hm f hf]⟩
  | OutOfFuel => rw [hc] at h; exact absurd h.symm hr

theorem peelK_plain {k : LK} {e : Expr} (h1 : ∀ a, e ≠ .BVUnsignedToSigned a)
    (h2 : ∀ c a b, e ≠ .IfExpr c a b) : peelK k e = e := by
  simp only [peelK]; cases e <;> first | rfl | exact absurd rfl (h1 _) | exact absurd rfl (h2 _ _ _)

theorem peelK_ite {k : LK} {c a b : Expr} :
    peelK k (.IfExpr c a b) = .IfExpr c (peelK k a) (peelK k b) := by
  cases k <;> rfl

theorem st_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {env : Env} {k : LK} {e : Expr}
    (h : ∃ m, ∀ f, m ≤ f → fevalA A G O P f env (peelK k e) = .Stuck) :
    ∃ m, ∀ f, m ≤ f → fevalA A G O P f env e = .Stuck :=
  let ⟨m, hm⟩ := h; ⟨m, fun f hf => peelK_stuck (hm f hf)⟩

theorem not_stuck_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : fevalA A G O P fuel env (.Not e) = .Stuck)
    (hb : ∀ v, fevalA A G O P fuel env e = .Ok v → ∃ b, v = .BoolV b) :
    fevalA A G O P fuel env e = .Stuck := by
  rw [fevalA, feval_boolA] at h
  cases he : fevalA A G O P fuel env e with
  | Ok v => obtain ⟨b, rfl⟩ := hb v he; simp [he] at h
  | Stuck => rfl
  | OutOfFuel => simp [he] at h

theorem cmp_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} :
    (fevalA A G O P fuel env (.GreaterThan a b) = .Ok v ∨
      fevalA A G O P fuel env (.GreaterEquals a b) = .Ok v ∨
      fevalA A G O P fuel env (.LessThan a b) = .Ok v ∨
      fevalA A G O P fuel env (.LessEquals a b) = .Ok v) → ∃ c, v = .BoolV c := by
  intro h
  rcases h with h | h | h | h <;> simp only [fevalA] at h <;>
    repeat' (first | (split at h) | (cases h; exact ⟨_, rfl⟩) | cases h)

theorem and_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {l : List Expr} {v : Value}, feval_andA A G O P fuel env l = .Ok v → ∃ c, v = .BoolV c
  | [], v, h => by simp [feval_andA] at h; exact ⟨_, h.symm⟩
  | e :: l, v, h => by
    rw [feval_andA] at h
    split at h
    · next c _ =>
      cases c
      · simp at h; exact ⟨_, h.symm⟩
      · simp only [dite_true] at h; exact and_bool h
    · cases h
    · cases h

theorem impl_bool {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {a b : Expr} {v : Value} (h : fevalA A G O P fuel env (.Implies a b) = .Ok v) :
    ∃ c, v = .BoolV c := by
  simp only [fevalA] at h
  repeat' (first | (split at h) | (cases h; exact ⟨_, rfl⟩) | cases h)

theorem bool_of_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {b : Bool} (h : fevalA A G O P fuel env e = .Ok (.BoolV b)) :
    feval_boolA A G O P fuel env e = .Ok b := by
  rw [feval_boolA, h]

theorem bool_of_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : fevalA A G O P fuel env e = .Stuck) : feval_boolA A G O P fuel env e = .Stuck := by
  rw [feval_boolA, h]

theorem bin_signed_stuck {o : BvBin} {w x w' y : Int}
    (h : o.f (.BVV true w x) (.BVV true w' y) = .Stuck) :
    o.f (.BVV false w x) (.BVV false w' y) = .Stuck := by
  cases o <;> simp_all [BvBin.f, bv_binary, arith_plus, arith_minus, arith_times, same_bv]

theorem un_bvv (o : BvUn) (s : Bool) (w x : Int) : o.f (.BVV s w x) ≠ .Stuck := by
  cases o <;> simp [BvUn.f, bvNotV, arith_neg, bv_cast]

theorem has_isPrim_bv {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop}
    {s : Bool} {w : Int} {v : Value} (h : Has T Cd (.bv s w) v) : IsPrim v = true := by
  cases h; rfl

theorem int_of_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} (h : fevalA A G O P fuel env e = .Stuck) : feval_intA A G O P fuel env e = .Stuck := by
  rw [feval_intA, h]

theorem int_of_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {e : Expr} {i : Int} (h : fevalA A G O P fuel env e = .Ok (.IntV i)) :
    feval_intA A G O P fuel env e = .Ok i := by
  rw [feval_intA, h]

theorem list_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr}, feval_listA A G O P fuel env es = .Stuck →
      ∃ a ∈ es, fevalA A G O P fuel env a = .Stuck
  | [], h => by simp [feval_listA] at h
  | e :: es, h => by
    rw [feval_listA] at h
    split at h
    · split at h
      · cases h
      · next hr => obtain ⟨a, ha, h⟩ := list_stuck hr; exact ⟨a, .tail _ ha, h⟩
      · cases h
    · next he => exact ⟨e, .head _, he⟩
    · cases h

theorem nth_ok_of {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env} :
    ∀ {es : List Expr} {vs : List Value} {i : Int} {e : Expr},
      feval_listA A G O P fuel env es = .Ok vs → nthE es i = some e → nth vs i ≠ .Stuck
  | [], _, _, _, _, h => by simp [nthE] at h
  | e :: es, vs, i, e0, hl, h => by
    rw [feval_listA] at hl
    split at hl
    · split at hl
      · next v hv vs' hvs =>
        cases hl
        rw [nth]
        simp only [nthE] at h
        split
        · simp
        · next hi => simp only [hi, ↓reduceIte] at h; exact nth_ok_of hvs h
      · cases hl
      · cases hl
    · cases hl
    · cases hl

theorem tuple_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {es : List Expr} : fevalA A G O P fuel env (.Tuple es) = .Stuck ↔
      feval_listA A G O P fuel env es = .Stuck := by
  rw [fevalA]; split <;> simp_all

theorem nth_vrs_stuck {K : Id → Option Id} {C : Codes} :
    ∀ {vs vs' : List Value} {i : Int}, VRs K C vs vs' → nth vs i = .Stuck → nth vs' i = .Stuck
  | _, _, _, .nil, h => h
  | _, _, i, .cons _ hs, h => by
    rw [nth] at h ⊢
    split
    · next hi => simp [hi] at h
    · next hi => simp only [hi, dite_false] at h; exact nth_vrs_stuck hs h

theorem nth_has_ok {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} :
    ∀ {ks : List LK} {vs : List Value} {i : Int} {k : LK},
      Has T Cd (.tuple ks) (.TupleV vs) → nthK ks i = some k → nth vs i ≠ .Stuck
  | [], _, _, _, _, hk => by simp [nthK] at hk
  | _ :: _, _ :: _, i, _, hh, hk => by
    cases hh with
    | tupleCons _ hr =>
    simp only [nthK] at hk
    rw [nth]
    by_cases hi : i = 1
    · simp [hi]
    · simp only [hi, ↓reduceIte, ↓reduceDIte] at hk ⊢; exact nth_has_ok hr hk
  | _ :: _, [], _, _, hh, _ => by cases hh

theorem nth_vks_stuck {K : Id → Option Id} {C : Codes} :
    ∀ {ks : List LK} {vs vs' : List Value} {i : Int}, VKs K C ks vs vs' → nth vs i = .Stuck →
      nth vs' i = .Stuck
  | [], [], [], _, _, h => h
  | _ :: _, _ :: _, _ :: _, i, ⟨_, hs⟩, h => by
    rw [nth] at h ⊢
    split
    · next hi => simp [hi] at h
    · next hi => simp only [hi, dite_false] at h; exact nth_vks_stuck hs h
  | [], _ :: _, _, _, h, _ | [], [], _ :: _, _, h, _ | _ :: _, [], _, _, h, _
  | _ :: _, _ :: _, [], _, h, _ => by simp [VKs] at h

theorem peelK_sub {k k' : LK} (_ : Sub k k' = true) (e : Expr) : peelK k' e = peelK k e := rfl

theorem kprim {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} (v v' : Value) (hh : Has T Cd .prim v) (r : VK K C .prim v v') :
    v' = v := vr_prim r (by cases hh; assumption)

theorem kint {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} (v v' : Value) (hh : Has T Cd .int v) (r : VK K C .int v v') :
    v' = v := vr_prim r (by cases hh; rfl)

theorem kreal {K : Id → Option Id} {T : Id → Option (Id × List Ty × List LK)}
    {Cd : Id → Value → Prop} (v v' : Value) (hh : Has T Cd .real v) (r : VK K C .real v v') :
    v' = v := vr_prim r (by cases hh; rfl)

theorem signed_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {x : Expr} {v : Value} (h : fevalA A G O P fuel env (.BVUnsignedToSigned x) = .Ok v) :
    ∃ w y, fevalA A G O P fuel env x = .Ok (.BVV false w y) ∧ v = .BVV true w y := by
  rw [fevalA] at h
  split at h
  · next u hu =>
    split at h
    · cases h; exact ⟨_, _, hu, rfl⟩
    · cases h
  · cases h
  · cases h

theorem prim_value_eq {O : Oracle} (hO : O.Sound) (P Q : Program) (fuel : Int) {va : Value}
    (hp : IsPrim va = true) (vb : Value) :
    O.value_eq P fuel va vb = O.value_eq Q fuel va vb := by
  rw [hO.value_eq, hO.value_eq (P := Q)]
  cases va <;> simp_all [IsPrim]

theorem isCtor_stuck {K : Id → Option Id} {C : Codes} {v v' : Value} (r : VR K C v v') (c c' : Id)
    (h : (match v with
      | .ADTV d _ _ => Result.Ok (Value.BoolV (decide (c = d)))
      | _ => Result.Stuck) = Result.Stuck) :
    (match v' with
      | .ADTV d _ _ => Result.Ok (Value.BoolV (decide (c' = d)))
      | _ => Result.Stuck) = Result.Stuck := by
  cases r with
  | prim hp => cases v <;> simp_all [IsPrim]
  | adt => simp at h
  | _ => rfl

theorem select_lowered_stuck {S : LSig} {C : Codes}
    (hinj : ∀ f g f', S.fields f = some f' → S.fields g = some f' → f = g) :
    ∀ {fs fs' : List Param} {vs vs' : List Value},
    FieldsOk S.fields (fieldNames fs) (fieldNames fs') →
    VRs S.ctors C vs vs' → ∀ {sel sel' : Id}, S.fields sel = some sel' →
      select_field fs vs sel = .Stuck → select_field fs' vs' sel' = .Stuck
  | [], [], _, _, _, _, _, _, _, _ => by simp [select_field]
  | .Param f _ :: fs, .Param f' _ :: fs', v :: vs, v' :: vs', hf, .cons _ hvs, sel, sel', hs, h => by
    simp only [fieldNames, FieldsOk] at hf
    obtain ⟨hff, hr⟩ := hf
    by_cases hfs : f = sel
    · subst hfs
      simp [select_field] at h
    · have hne : f' ≠ sel' := fun e => hfs (hinj _ _ _ hff (e ▸ hs))
      simp only [select_field, hfs, dite_false] at h
      simp only [select_field, hne, dite_false]
      exact select_lowered_stuck hinj hr hvs hs h
  | .Param _ _ :: _, .Param _ _ :: _, [], [], _, _, _, _, _, _ => by simp [select_field]
  | .Param _ _ :: _, .Param _ _ :: _, [], _ :: _, _, hv, _, _, _, _ => by cases hv
  | .Param _ _ :: _, .Param _ _ :: _, _ :: _, [], _, hv, _, _, _, _ => by cases hv
  | [], .Param _ _ :: _, _, _, hf, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf
  | .Param _ _ :: _, [], _, _, hf, _, _, _, _, _ => by simp [fieldNames, FieldsOk] at hf

theorem fcall_stuck_inv {Am : Asm} {G : Graph} {O : Oracle} {Q : Program} {f : Id}
    {tparams params : List Id} {body : Expr}
    (hG : G f = none) (h : FunIn f tparams params body Q) {fuel : Int} {tps : List Ty}
    {tenv : List TypeBinding} {vs : List Value}
    (hc : fcallA Am G O Q fuel f tps tenv vs = .Stuck) :
    0 < fuel ∧ (bind_all params vs = .Stuck ∨ ∃ bs, bind_all params vs = .Ok bs ∧
      fevalA Am G O Q (fuel - 1) (Env.Env (bind_types tparams tps tenv) bs) body = .Stuck) := by
  cases Q with
  | Program fns cs ss is eqs _ =>
  obtain ⟨_, _, h⟩ : ∃ pts r, lookup_fun fns f = .Ok (.FunDef f tparams params pts r body) := h
  rw [fcallA] at hc
  by_cases hf : fuel ≤ 0
  · rw [dite_eq_left_of_eq_true (eq_true hf)] at hc
    cases hc
  · rw [dite_eq_right_of_eq_false (eq_false hf), hG] at hc
    simp only [h] at hc
    split at hc
    · next bs hbs => exact ⟨by omega, .inr ⟨bs, hbs, hc⟩⟩
    · next hbs => exact ⟨by omega, .inl hbs⟩
    · cases hc

theorem assume_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {J e : Expr} {h : Value} (hJ : fevalA A G O P fuel env J = .Ok h)
    (hn : ∀ b, h = .BoolV b → b = false) : fevalA A G O P fuel env (.Assume J e) = .Stuck := by
  rw [fevalA, feval_boolA, hJ]
  cases h with
  | BoolV b => rw [hn b rfl]; rfl
  | _ => rfl


section FpStuck
variable {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}

theorem rm_stuck {r : Expr} (h : feval_rmA A G O P fuel env r = .Stuck) :
    fevalA A G O P fuel env r = .Stuck ∨ ∃ v, fevalA A G O P fuel env r = .Ok v ∧
      ∀ m, v = .RoundingModeV m → False := by
  rw [feval_rmA] at h
  split at h
  · next v hv =>
    split at h
    · cases h
    · next hn => exact .inr ⟨v, hv, hn⟩
  · next hv => exact .inl hv
  · cases h

theorem un_stuck {u : FpU} {a : Expr} (h : fevalA A G O P fuel env (u.expr a) = .Stuck) :
    fevalA A G O P fuel env a = .Stuck ∨ ∃ v, fevalA A G O P fuel env a = .Ok v ∧
      ∀ e s x, v = .FPV e s x → False := by
  cases u <;> simp only [FpU.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr ⟨?_, ?_, ?_⟩; rotate_left 1; all_goals assumption)

theorem bin_stuck {o : FpB} {a b : Expr} (h : fevalA A G O P fuel env (o.expr a b) = .Stuck) :
    fevalA A G O P fuel env a = .Stuck ∨ (∃ va, fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Stuck) ∨ ∃ va vb, fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Ok vb ∧ fp_binary o.op .RNE va vb = .Stuck := by
  cases o <;> simp only [FpB.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩); rotate_left 2; all_goals assumption)

theorem run_stuck {u : FpRU} {r a : Expr} (h : fevalA A G O P fuel env (u.expr r a) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ ∃ m v, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok v ∧ ∀ e s x, v = .FPV e s x → False := by
  cases u <;> simp only [FpRU.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩); rotate_left 2; all_goals assumption)

theorem rbin_stuck {o : FpRB} {r a b : Expr}
    (h : fevalA A G O P fuel env (o.expr r a b) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ (∃ m va, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok va ∧ fevalA A G O P fuel env b = .Stuck) ∨
      ∃ m va vb, feval_rmA A G O P fuel env r = .Ok m ∧ fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Ok vb ∧ fp_binary o.op m va vb = .Stuck := by
  cases o <;> simp only [FpRB.expr, fevalA] at h <;> split at h <;> (try split at h) <;>
    (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr (.inl ⟨?_, ?_, ?_, ?_, ?_⟩)); rotate_left 2; all_goals assumption)
    | (refine .inr (.inr (.inr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)); rotate_left 3; all_goals assumption)

theorem cast_stuck {e s : Int} {r a : Expr}
    (h : fevalA A G O P fuel env (.FPCast e s r a) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ ∃ m v, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok v ∧ fp_cast m e s v = .Stuck := by
  simp only [fevalA] at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩); rotate_left 2; all_goals assumption)

theorem toBv_stuck {w : Int} {sg : Bool} {r a : Expr}
    (h : fevalA A G O P fuel env (.FPToBV w sg r a) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ ∃ m v, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok v ∧ ∀ e s x, v = .FPV e s x → False := by
  simp only [fevalA] at h
  split at h <;> (try split at h) <;> (try split at h) <;>
    first
    | (cases h; done)
    | (refine .inl ?_ ; assumption)
    | (refine .inr (.inl ⟨?_, ?_, ?_⟩); rotate_left 1; all_goals assumption)
    | (refine .inr (.inr ⟨?_, ?_, ?_, ?_, ?_⟩); rotate_left 2; all_goals assumption)

theorem toReal_stuck {a : Expr} (h : fevalA A G O P fuel env (.FPToReal a) = .Stuck) :
    fevalA A G O P fuel env a = .Stuck ∨ (∃ v, fevalA A G O P fuel env a = .Ok v ∧
      ∀ e s x, v = .FPV e s x → False) ∨ ∃ e s x, fevalA A G O P fuel env a = .Ok (.FPV e s x) ∧
      fpToReal e s x = .Stuck := by
  simp only [fevalA] at h
  split at h
  · next v hv =>
    split at h
    · next e s x =>
      refine .inr (.inr ⟨e, s, x, hv, ?_⟩)
      unfold fpToReal
      split at h
      · next hc => rw [ite_eq_left hc]
      · next hc => rw [ite_eq_right hc]; exact h
    · next hn => exact .inr (.inl ⟨v, hv, hn⟩)
  · next hv => exact .inl hv
  · cases h

theorem fromBits_stuck {e s : Int} {a : Expr}
    (h : fevalA A G O P fuel env (.FPFromBinary e s a) = .Stuck) :
    fevalA A G O P fuel env a = .Stuck ∨ ∃ v, fevalA A G O P fuel env a = .Ok v ∧
      ∀ sg x, v = .BVV sg (e + s) x → False := by
  simp only [fevalA] at h
  split at h
  · next v hv =>
    split at h
    · next sg w x =>
      split at h
      · cases h
      · next hw => exact .inr ⟨_, hv, fun sg' x' he => by cases he; exact hw rfl⟩
    · next hn => exact .inr ⟨v, hv, fun sg x he => hn sg _ x he⟩
  · next hv => exact .inl hv
  · cases h

theorem fma_stuck {r a b c : Expr} (h : fevalA A G O P fuel env (.FPFMA r a b c) = .Stuck) :
    feval_rmA A G O P fuel env r = .Stuck ∨ (∃ m, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Stuck) ∨ (∃ m va, feval_rmA A G O P fuel env r = .Ok m ∧
      fevalA A G O P fuel env a = .Ok va ∧ fevalA A G O P fuel env b = .Stuck) ∨
      (∃ m va vb, feval_rmA A G O P fuel env r = .Ok m ∧ fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Ok vb ∧ fevalA A G O P fuel env c = .Stuck) ∨
      ∃ m va vb vc, feval_rmA A G O P fuel env r = .Ok m ∧ fevalA A G O P fuel env a = .Ok va ∧
      fevalA A G O P fuel env b = .Ok vb ∧ fevalA A G O P fuel env c = .Ok vc ∧
      ¬ ∃ e s x y z, va = .FPV e s x ∧ vb = .FPV e s y ∧ vc = .FPV e s z := by
  simp only [fevalA] at h
  split at h
  · next m hm =>
    split at h
    · next va ha =>
      split at h
      · next vb hb =>
        split at h
        · next vc hc =>
          refine .inr (.inr (.inr (.inr ⟨m, va, vb, vc, hm, ha, hb, hc, ?_⟩)))
          rintro ⟨e, s, x, y, z, rfl, rfl, rfl⟩
          simp at h
        · next hc => exact .inr (.inr (.inr (.inl ⟨m, va, vb, hm, ha, hb, hc⟩)))
        · cases h
      · next hb => exact .inr (.inr (.inl ⟨m, va, hm, ha, hb⟩))
      · cases h
    · next ha => exact .inr (.inl ⟨m, hm, ha⟩)
    · cases h
  · next hm => exact .inl hm
  · cases h

end FpStuck

theorem str_lift_ok {A A' : Asm} {G G' : Graph} {O : Oracle} {P P' : Program} {fuel : Int}
    {env env' : Env} {e e' : Expr}
    (hok : ∀ v, fevalA A G O P fuel env e = .Ok v →
      ∃ N : Int, ∀ f, N ≤ f → fevalA A' G' O P' f env' e' = .Ok v)
    {cs : List Int} (h : feval_stringA A G O P fuel env e = .Ok cs) :
    ∃ N : Int, ∀ f, N ≤ f → feval_stringA A' G' O P' f env' e' = .Ok cs := by
  obtain ⟨N, hN⟩ := hok _ (fstr_of h)
  exact ⟨N, fun f hf => by rw [feval_stringA, hN f hf]⟩

theorem int_lift_ok {A A' : Asm} {G G' : Graph} {O : Oracle} {P P' : Program} {fuel : Int}
    {env env' : Env} {e e' : Expr}
    (hok : ∀ v, fevalA A G O P fuel env e = .Ok v →
      ∃ N : Int, ∀ f, N ≤ f → fevalA A' G' O P' f env' e' = .Ok v)
    {i : Int} (h : feval_intA A G O P fuel env e = .Ok i) :
    ∃ N : Int, ∀ f, N ≤ f → feval_intA A' G' O P' f env' e' = .Ok i := by
  obtain ⟨N, hN⟩ := hok _ (fint_of h)
  exact ⟨N, fun f hf => by rw [feval_intA, hN f hf]⟩

theorem str_lift_stuck {A A' : Asm} {G G' : Graph} {O : Oracle} {P P' : Program} {fuel : Int}
    {env env' : Env} {e e' : Expr}
    (hok : ∀ v, fevalA A G O P fuel env e = .Ok v →
      ∃ N : Int, ∀ f, N ≤ f → fevalA A' G' O P' f env' e' = .Ok v)
    (hst : fevalA A G O P fuel env e = .Stuck →
      ∃ m : Int, ∀ f, m ≤ f → fevalA A' G' O P' f env' e' = .Stuck)
    (h : feval_stringA A G O P fuel env e = .Stuck) :
    ∃ m : Int, ∀ f, m ≤ f → feval_stringA A' G' O P' f env' e' = .Stuck := by
  rw [feval_stringA] at h
  cases he : fevalA A G O P fuel env e with
  | Ok v =>
    rw [he] at h
    obtain ⟨N, hN⟩ := hok v he
    exact ⟨N, fun f hf => by rw [feval_stringA, hN f hf]; exact h⟩
  | Stuck =>
    obtain ⟨m, hm⟩ := hst he
    exact ⟨m, fun f hf => by rw [feval_stringA, hm f hf]⟩
  | OutOfFuel => rw [he] at h; cases h

theorem int_lift_stuck {A A' : Asm} {G G' : Graph} {O : Oracle} {P P' : Program} {fuel : Int}
    {env env' : Env} {e e' : Expr}
    (hok : ∀ v, fevalA A G O P fuel env e = .Ok v →
      ∃ N : Int, ∀ f, N ≤ f → fevalA A' G' O P' f env' e' = .Ok v)
    (hst : fevalA A G O P fuel env e = .Stuck →
      ∃ m : Int, ∀ f, m ≤ f → fevalA A' G' O P' f env' e' = .Stuck)
    (h : feval_intA A G O P fuel env e = .Stuck) :
    ∃ m : Int, ∀ f, m ≤ f → feval_intA A' G' O P' f env' e' = .Stuck := by
  rw [feval_intA] at h
  cases he : fevalA A G O P fuel env e with
  | Ok v =>
    rw [he] at h
    obtain ⟨N, hN⟩ := hok v he
    exact ⟨N, fun f hf => by rw [feval_intA, hN f hf]; exact h⟩
  | Stuck =>
    obtain ⟨m, hm⟩ := hst he
    exact ⟨m, fun f hf => by rw [feval_intA, hm f hf]⟩
  | OutOfFuel => rw [he] at h; cases h

theorem pids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => rfl
  | .Param _ _ :: ps => by simp [param_ids, pids_length ps]

theorem envOk_beta {A : Asm} {C : Codes} {Cd : Id → Value → Prop} {Bf : Int}
    {Γ : Id → Option (Expr × LK)} {ps : List Param} {b : Expr} {es : List Expr}
    {tys : List TypeBinding} {vars : List Binding} {env' : Env} {fuel : Int} {vs : List Value}
    {bs : List Binding}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd Bf Γ (.Env tys vars) env' CT)
    (hvs : feval_listA A noGraph O Ps fuel (.Env tys vars) es = .Ok vs)
    (hbs : bind_all (param_ids ps) vs = .Ok bs) :
    EnvOk G O P S.ctors C S.kinds Cd Bf (betaCtx Γ (param_ids ps) es (.Lambda ps b))
      (Env.Env tys (append_env bs (sort_bindings (trim_vars (.Lambda ps b) [] vars)))) env' CT := by
  intro p y k' hp
  unfold betaCtx at hp
  split at hp
  · next hmem =>
    unfold inlineCtx at hp
    split at hp
    · next x hx =>
      obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
      obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
      simp only [fevalA, h1, Result.Ok.injEq] at hw2
      subst hw2
      exact ⟨_, by simpa [env_vars] using lookup_append_of _ hw1, h2, u', h3, h4⟩
    · next i hx =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
      simp only [fevalA, Result.Ok.injEq] at hw2
      subst hw2
      exact ⟨_, by simpa [env_vars] using lookup_append_of _ hw1, .int i, _,
        .prim rfl, fun _ _ => by simp only [fevalA]⟩
    · cases hp
  · next hmem =>
    split at hp
    · next hfr =>
      obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ p y k' hp
      refine ⟨u, ?_, h2, u', h3, h4⟩
      simp only [env_vars] at h1 ⊢
      rw [lookup_append_not _ hbs hmem, Inox.Canon.lookup_sort_trim hfr]
      exact h1
    · cases hp

theorem envOk_betaInl {A : Asm} {C : Codes} {Cd : Id → Value → Prop} {Bf : Int}
    {Γ : Id → Option (Expr × LK)} {ps : List Param} {es : List Expr}
    {tys : List TypeBinding} {env env' : Env} {fuel : Int} {vs : List Value}
    {bs : List Binding}
    (hΓ : EnvOk G O P S.ctors C S.kinds Cd Bf Γ env env' CT)
    (hvs : feval_listA A noGraph O Ps fuel env es = .Ok vs)
    (hbs : bind_all (param_ids ps) vs = .Ok bs) :
    EnvOk G O P S.ctors C S.kinds Cd Bf (inlineCtx Γ (param_ids ps) es)
      (Env.Env tys (append_env bs [])) env' CT := by
  intro p y k' hp
  unfold inlineCtx at hp
  split at hp
  · next x hx =>
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
    obtain ⟨u, h1, h2, u', h3, h4⟩ := hΓ x y k' hp
    simp only [fevalA, h1, Result.Ok.injEq] at hw2
    subst hw2
    exact ⟨_, by simpa [env_vars] using lookup_append_of [] hw1, h2, u', h3, h4⟩
  · next i hx =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨w, hw1, hw2⟩ := zip_lookup_eval _ es hvs hbs p _ hx
    simp only [fevalA, Result.Ok.injEq] at hw2
    subst hw2
    exact ⟨_, by simpa [env_vars] using lookup_append_of [] hw1, .int i, _,
      .prim rfl, fun _ _ => by simp only [fevalA]⟩
  · cases hp

/-! ### Operations on sets and maps that don't get stuck

The operations on the elements of sets and the entries of maps compare values with `value_eq`
only. Where it has an answer for the values compared (`D`), they have one too: they don't get
stuck, so a set or map operation of the input gets stuck only where an operand does. -/

section SetOk

theorem so_contains {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, D x) (hv : D v) :
    ∃ b, O.set_contains P fuel xs v = .Ok b :=
  ⟨_, contains_ok hO (fun x hm => hD (hx x hm) hv)⟩

theorem so_insert {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {xs : List Value} {v : Value} (hx : ∀ x ∈ xs, D x) (hv : D v) :
    ∃ ys, set_insert O P fuel xs v = .Ok ys ∧ ∀ y ∈ ys, D y := by
  have hc : ∀ y ∈ v :: xs, D y := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hv
    · exact hx y hy
  unfold set_insert
  split
  · exact ⟨_, rfl, hc⟩
  · obtain ⟨b, hb⟩ := so_contains hO hD hx hv
    rw [hb]
    simp only []
    split
    · exact ⟨_, rfl, hx⟩
    · exact ⟨_, rfl, hc⟩

theorem so_insert_all {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r) :
    ∀ {vs xs : List Value}, (∀ x ∈ xs, D x) → (∀ v ∈ vs, D v) →
      ∃ ys, set_insert_all O P fuel xs vs = .Ok ys
  | [], xs, _, _ => ⟨xs, by simp only [set_insert_all]⟩
  | v :: vs, xs, hx, hv => by
    obtain ⟨ys, h1, h2⟩ := so_insert hO hD hx (hv v (.head _))
    simp only [set_insert_all, h1]
    exact so_insert_all hO hD h2 (fun w hw => hv w (.tail _ hw))

theorem so_filter {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {ys : List Value} {keep : Bool} (hy : ∀ y ∈ ys, D y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) → ∃ zs, set_filter O P fuel xs ys keep = .Ok zs
  | [], _ => ⟨[], by simp only [set_filter]⟩
  | x :: xs, hx => by
    obtain ⟨b, hb⟩ := so_contains hO hD hy (hx x (.head _))
    obtain ⟨zs, hz⟩ := so_filter hO hD (keep := keep) hy (xs := xs) (fun w hw => hx w (.tail _ hw))
    by_cases hk : b = keep
    · exact ⟨x :: zs, by simp only [set_filter, hb, hz, hk, dite_true]⟩
    · exact ⟨zs, by simp only [set_filter, hb, hz, hk, dite_false]⟩

theorem so_map_get {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {k d : Value} (hk : D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      ∃ r, O.map_get P fuel xs k d = .Ok r
  | [], _ => ⟨d, by rw [hO.map_get]⟩
  | .MapEntry x y :: xs, hx => by
    obtain ⟨b, hb⟩ := hD (hx x y (.head _)) hk
    rw [hO.map_get]
    simp only [hb]
    split
    · exact ⟨_, rfl⟩
    · exact so_map_get hO hD hk (fun a c hm => hx a c (.tail _ hm))

theorem so_map_remove {O : Oracle} {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {k : Value} (hk : D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      ∃ ys, map_remove O P fuel xs k = .Ok ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ ys → D a
  | [], _ => ⟨[], by simp only [map_remove], by simp⟩
  | .MapEntry x y :: xs, hx => by
    obtain ⟨b, hb⟩ := hD (hx x y (.head _)) hk
    obtain ⟨ys, h1, h2⟩ := so_map_remove hD hk (xs := xs) (fun a c hm => hx a c (.tail _ hm))
    rw [map_remove]
    simp only [hb, h1]
    split
    · exact ⟨_, rfl, fun a c hm => hx a c (.tail _ hm)⟩
    · refine ⟨_, rfl, fun a c hm => ?_⟩
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact hx _ _ (.head _)
      · exact h2 a c h

theorem so_map_put {O : Oracle} {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {k v : Value} (hk : D k) {xs : List MapEntry} (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → D a) :
    ∃ ys, map_put O P fuel xs k v = .Ok ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ ys → D a := by
  obtain ⟨ys, h1, h2⟩ := so_map_remove hD hk hx
  refine ⟨.MapEntry k v :: ys, by simp only [map_put, h1], fun a c hm => ?_⟩
  rcases List.mem_cons.mp hm with h | h
  · cases h; exact hk
  · exact h2 a c h

theorem so_map_without {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {ks : List Value} (hks : ∀ k ∈ ks, D k) :
    ∀ {xs : List MapEntry}, (∀ a b, MapEntry.MapEntry a b ∈ xs → D a) →
      ∃ ys, map_without O P fuel xs ks = .Ok ys ∧ ∀ a b, MapEntry.MapEntry a b ∈ ys → D a
  | [], _ => ⟨[], by simp only [map_without], by simp⟩
  | .MapEntry x y :: xs, hx => by
    obtain ⟨b, hb⟩ := so_contains hO hD hks (hx x y (.head _))
    obtain ⟨ys, h1, h2⟩ := so_map_without hO hD hks (xs := xs) (fun a c hm => hx a c (.tail _ hm))
    rw [map_without]
    simp only [hb, h1]
    split
    · exact ⟨_, rfl, h2⟩
    · refine ⟨_, rfl, fun a c hm => ?_⟩
      rcases List.mem_cons.mp hm with h | h
      · cases h; exact hx _ _ (.head _)
      · exact h2 a c h

theorem so_map_take {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {xs : List MapEntry} {d : Value} (hx : ∀ a b, MapEntry.MapEntry a b ∈ xs → D a) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, D k) →
      (∀ a b, MapEntry.MapEntry a b ∈ acc → D a) → ∃ zs, map_take O P fuel acc ks xs d = .Ok zs
  | [], acc, _, _ => ⟨acc, by simp only [map_take]⟩
  | k :: ks, acc, hks, hacc => by
    obtain ⟨r, hr⟩ := so_map_get hO hD (d := d) (hks k (.head _)) hx
    obtain ⟨ys, h1, h2⟩ := so_map_put hD (v := r) (hks k (.head _)) hacc
    rw [map_take]
    simp only [hr, h1]
    exact so_map_take hO hD hx (fun w hw => hks w (.tail _ hw)) h2

theorem so_subset {O : Oracle} (hO : O.Sound) {P : Program} {fuel : Int}
    {D : Value → Prop} (hD : ∀ {a b}, D a → D b → ∃ r, O.value_eq P fuel a b = .Ok r)
    {ys : List Value} (hy : ∀ y ∈ ys, D y) :
    ∀ {xs : List Value}, (∀ x ∈ xs, D x) → ∃ b, O.subset P fuel xs ys = .Ok b
  | [], _ => ⟨true, by rw [hO.subset]⟩
  | x :: xs, hx => by
    obtain ⟨b, hb⟩ := so_contains hO hD hy (hx x (.head _))
    rw [hO.subset]
    simp only [hb]
    split
    · exact so_subset hO hD hy (fun w hw => hx w (.tail _ hw))
    · exact ⟨_, rfl⟩

theorem pw_dom {R : Value → Value → Prop} :
    ∀ {xs xs' : List Value}, Pw R xs xs' → ∀ x ∈ xs, ∃ x', R x x'
  | [], [], _, x, hx => by simp at hx
  | y :: ys, y' :: ys', ⟨h1, h2⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, h1⟩
    · exact pw_dom h2 x hx
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp [Pw] at h

theorem pwe_dom {Rk Rw : Value → Value → Prop} :
    ∀ {xs xs' : List MapEntry}, PwE Rk Rw xs xs' →
      ∀ a b, MapEntry.MapEntry a b ∈ xs → ∃ a', Rk a a'
  | [], [], _ => fun _ _ h => by cases h
  | .MapEntry x y :: xs, .MapEntry _ _ :: _, ⟨hx, _, hr⟩ => fun a b h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨_, hx⟩
    · exact pwe_dom hr a b h
  | [], _ :: _, h | _ :: _, [], h => by simp [PwE] at h

/-- The entries of a finite map with one more pair get stuck on the entries before it, on its
key, on its value, or on putting it. -/
theorem map_entries_append_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int}
    {env : Env} :
    ∀ {ps : List ExprPair} {x y : Expr} {acc : List MapEntry},
      feval_map_entriesA A G O P fuel env acc (ps ++ [.ExprPair x y]) = .Stuck →
      feval_map_entriesA A G O P fuel env acc ps = .Stuck ∨
      ∃ xs, feval_map_entriesA A G O P fuel env acc ps = .Ok xs ∧
        (fevalA A G O P fuel env x = .Stuck ∨ ∃ xv, fevalA A G O P fuel env x = .Ok xv ∧
          (fevalA A G O P fuel env y = .Stuck ∨ ∃ yv, fevalA A G O P fuel env y = .Ok yv ∧
            map_put O P fuel xs xv yv = .Stuck))
  | [], x, y, acc, h => by
    simp only [List.nil_append, feval_map_entriesA] at h
    refine .inr ⟨acc, by simp only [feval_map_entriesA], ?_⟩
    split at h
    · next xv hx =>
      refine .inr ⟨xv, hx, ?_⟩
      split at h
      · next yv hy =>
        refine .inr ⟨yv, hy, ?_⟩
        split at h
        · simp [] at h
        · assumption
        · cases h
      · next hy => exact .inl hy
      · cases h
    · next hx => exact .inl hx
    · cases h
  | .ExprPair a b :: ps, x, y, acc, h => by
    simp only [List.cons_append, feval_map_entriesA] at h ⊢
    split at h
    · next av ha =>
      split at h
      · next bv hb =>
        split at h
        · next acc2 hp =>
          exact map_entries_append_stuck h
        · exact .inl (by simp)
        · cases h
      · exact .inl (by simp)
      · cases h
    · exact .inl (by simp)
    · cases h

end SetOk

/-- An operand of a set operation that gets stuck as a set gets stuck, where it has a set value
whenever it has one. -/
theorem setA_stuck {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {t : Expr} (h : feval_setA A G O P fuel env t = .Stuck)
    (hs : ∀ w, fevalA A G O P fuel env t = .Ok w → ∃ B xs, w = .SetV B xs) :
    fevalA A G O P fuel env t = .Stuck := by
  simp only [feval_setA] at h
  split at h
  · next w hw =>
    obtain ⟨B, xs, rfl⟩ := hs w hw
    cases h
  · assumption
  · cases h

theorem setA_ok {A : Asm} {G : Graph} {O : Oracle} {P : Program} {fuel : Int} {env : Env}
    {t : Expr} {v : Value} (h : feval_setA A G O P fuel env t = .Ok v) :
    fevalA A G O P fuel env t = .Ok v := by
  simp only [feval_setA] at h
  split at h
  · next w hw =>
    split at h
    · cases h; exact hw
    · cases h
  all_goals cases h

theorem pm_dom {R : Value → Value → Prop} {xs xs' : List Value} (h : Pm R xs xs') :
    ∀ x ∈ xs, ∃ x', R x x' :=
  fun x hx => let ⟨x', _, r⟩ := h.1 x hx; ⟨x', r⟩

theorem has_setV {T : Id → Option (Id × List Ty × List LK)} {Cd : Id → Value → Prop} {e : EK}
    {w : Value} (h : Has T Cd (.set e) w ∨ Has T Cd (.mset e) w) : ∃ B xs, w = .SetV B xs := by
  rcases h with h | h <;> cases h <;> exact ⟨_, _, rfl⟩

/-- What `lowers_stuck` needs under partial functions: where the input has partial functions,
the signature lowers under partial functions, and the graphs of the lowered applications,
the codes of the uninterpreted functions and the free functions that calls are lowered to calls
of get stuck where the applications, the uninterpreted calls and the calls of the input do. -/
def PartialOk (G : Graph) (O : Oracle) (Ps _P : Program) (S : LSig) (C : Codes)
    (Cd : Id → Value → Prop) (CT : DCodes := DCodes.all) : Prop :=
  partialFns Ps = true → S.isPartial = true ∧
    (∀ g ks k, S.apps g = some (ks, k) → ∀ w w', Cd g w → VR S.ctors C w w' →
      (∀ ps b env, w = .ClosureV ps b env → ∃ j B, w' = .IntV j ∧ codesAt CT g C j = some B ∧ B w) →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel, fapply noGraph O Ps fuel w vs = .Stuck →
          ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck) ∧
    (∀ f c g, S.unints f = some (c, g) → ∃ gc w', G c = some gc ∧ gc [] = .Ok w' ∧
      (∀ t, S.utyp f = some t → ∃ gt, G t = some gt ∧ gt [w'] = .Ok (.BoolV true)) ∧
      ∀ fuel vs, unintEval O Ps fuel f vs = .Stuck → ∀ ks k vs', S.apps g = some (ks, k) →
        Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
          ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck) ∧
    (∀ f θ c g, S.unintsT f = some (θ, c, g) → ∃ gc w', G c = some gc ∧
      gc [] = .Ok w' ∧ ∀ fuel vs, unintEvalAt O Ps fuel f θ vs = .Stuck →
        ∀ ks k vs', S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
            ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck) ∧
    (∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) → fcall noGraph O Ps fuel f tps tenv vs = .Stuck →
        ∃ gg, G g = some gg ∧ gg vs = .Stuck)

/-- Where the input has no partial functions, nothing is needed. -/
theorem partialOk_total {G : Graph} {O : Oracle} {Ps P : Program} {S : LSig} {C : Codes}
    {Cd : Id → Value → Prop} {CT : DCodes} (h : partialFns Ps = false) :
    PartialOk G O Ps P S C Cd CT :=
  fun hp => by rw [h] at hp; cases hp

set_option maxHeartbeats 1000000 in
/-- A lowered expression gets stuck where the expression does, with enough fuel, under partial
functions: the instances that the quantifiers of the input skip are skipped by the lowered ones
too. The graphs of the lowered applications get stuck where the applications that they answer
do. -/
theorem lowers_stuck {A : Asm} (hO : O.Sound) (hF : Funs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f g ks k, S.funs f = some (g, ks, k) → G g = none)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply noGraph O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.ctors C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∀ fuel vs r,
      unintEvalAt O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply noGraph O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall noGraph O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : RefsOk G O Ps C Cd S CT)
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound G O Ps P C Cd S CT)
    (hDk : CT.plain = false → ∀ c, CT.fk c = (S.kinds c).map (fun x => x.2.2))
    (hAle : A.Le (asmC noGraph O Ps)) (hAl : Inox.FLocal.ALocal A)
    (hA : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {ps ps' : List Param}
      {ks : List LK} {b b' : Expr}, PrimPs Θ ps ps' ks →
      S.urefs = [] → Lowers (S.at Θ) (forallsCtx Γ (param_ids ps) (param_ids ps') ks) b b'
        (propK b) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A env ps b = some r →
          asmC G O P env' ps' b' = some r)
    (hAs : ∀ {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {p p' : Expr},
      Lowers (S.at Θ) Γ p p' (propK p) →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ r, A.as env p = some r →
          (asmC G O P).as env' p' = some r)
    (hSP : S.isPartial = true)
    (hAppS : ∀ g ks k, S.apps g = some (ks, k) → ∀ w w', Cd g w → VR S.ctors C w w' →
      (∀ ps b env, w = .ClosureV ps b env → ∃ j B, w' = .IntV j ∧ codesAt CT g C j = some B ∧ B w) →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel, fapply noGraph O Ps fuel w vs = .Stuck →
          ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck)
    (hUnS : ∀ f c g, S.unints f = some (c, g) → ∃ gc w', G c = some gc ∧ gc [] = .Ok w' ∧
      (∀ t, S.utyp f = some t → ∃ gt, G t = some gt ∧ gt [w'] = .Ok (.BoolV true)) ∧
      ∀ fuel vs, unintEval O Ps fuel f vs = .Stuck → ∀ ks k vs', S.apps g = some (ks, k) →
        Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
          ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck)
    (hUnTS : ∀ f θ c g, S.unintsT f = some (θ, c, g) → ∃ gc w', G c = some gc ∧
      gc [] = .Ok w' ∧ ∀ fuel vs, unintEvalAt O Ps fuel f θ vs = .Stuck →
        ∀ ks k vs', S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
            ∃ gg, G g = some gg ∧ gg (w' :: vs') = .Stuck)
    (hGFS : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) → fcall noGraph O Ps fuel f tps tenv vs = .Stuck →
        ∃ gg, G g = some gg ∧ gg vs = .Stuck) :
    ∀ (n : Nat) {Θ : List (Id × Ty)} {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK},
      Lowers (S.at Θ) Γ e e' k →
      ∀ (B : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT →
        TyOk O Θ env → ∀ (fuel : Int), fuel ≤ n →
          fevalA A noGraph O Ps fuel env e = .Stuck →
            ∃ m : Int, ∀ f, m ≤ f → feval G O P f env' (peelK k e') = .Stuck := by
  have both := lowers_both (A := A) hO hF hC hG hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk
    hAle hAl hA hAs
  have hDom : ∀ {e : EK}, e.ok S.eqSorts = true → ∀ {fuel : Int} {a b : Value},
      (∃ a', VH S.kinds Cd S.ctors C e a a') → (∃ b', VH S.kinds Cd S.ctors C e b b') →
        ∃ r, O.value_eq Ps fuel a b = .Ok r :=
    by
      intro e hok fuel a b ⟨_, ra⟩ ⟨_, rb⟩
      obtain ⟨r, e1, _⟩ := vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq hok (fuel := fuel) ra rb
      exact ⟨r, e1⟩
  intro n
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  intro Θ Γ e e' k h
  have okAny : ∀ {Γ : Id → Option (Expr × LK)} {c c' : Expr}, Lowers (S.at Θ) Γ c c' .any →
      ∀ (Bf : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd Bf Γ env env' CT →
      TyOk O Θ env → ∀ fuel : Int, fuel ≤ n → ∀ v,
        fevalA A noGraph O Ps fuel env c = .Ok v →
          ∃ v', VR S.ctors C v v' ∧ ∃ B, ∀ f, B ≤ f → feval G O P f env' c' = .Ok v' := by
    intro Γ c c' hc Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨_, v', r, Ne, -, ev⟩ := (both n hc).1 Bf env env' hΓ hTy fuel hfn v hv
    exact ⟨v', r, max fuel Ne, fun f hf => ev f (by omega)⟩
  have okPrim : ∀ {Γ : Id → Option (Expr × LK)} {c c' : Expr} {k : LK},
      Lowers (S.at Θ) Γ c c' k →
      (∀ v v', Has S.kinds Cd k v → VK S.ctors C k v v' CT → v' = v) →
      ∀ (Bf : Int) (env env' : Env), EnvOk G O P S.ctors C S.kinds Cd Bf Γ env env' CT →
      TyOk O Θ env → ∀ fuel : Int, fuel ≤ n → ∀ v,
        fevalA A noGraph O Ps fuel env c = .Ok v →
          ∃ B : Int, ∀ f, B ≤ f → feval G O P f env' c' = .Ok v := by
    intro Γ c c' k hc hk Bf env env' hΓ hTy fuel hfn v hv
    obtain ⟨hh, v', r, Ne, -, ev⟩ := (both n hc).1 Bf env env' hΓ hTy fuel hfn v hv
    rw [hk v v' hh r] at ev
    exact ⟨max fuel Ne, fun f hf => ev f (by omega)⟩
  induction h
  case letSubst x a b b' e' k m hs hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn hst
    simp only [fevalA] at hst
    split at hst
    · next w hw =>
      rw [Inox.Simplified.substL_evalA hAl hw _ _ _ hs] at hst
      exact ihb Bf env env' hΓ hTy fuel hfn hst
    · next hsa =>
      rcases ht hSP with ht | ⟨m, ht⟩
      · exact absurd hsa (total_not_stuck (envOk_all hΓ) ht fuel)
      · exact ihb Bf env env' hΓ hTy fuel hfn (strict_stuck (envOk_all hΓ).has hsa m b' ht)
    · cases hst
  case lamLet ps a b0 b x c k hl hd args hvar hfr ht =>
    intro Bf env env' hΓ hTy fuel hfn hst
    exact absurd (hd ▸ hst) (lets_not_stuck fuel hΓ.has (ht hSP))
  case minusZeroNeg a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      cases hka
      simp only [arith_minus] at hs; cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case eqMapM a a' b b' kk w hk hw ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        split at hs
        · cases hs
        · next hr =>
          have h' := eqK_stuck hO hC.eqKinds hC.eqSrc
            (fun h => vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h) (.mmap kk w)
            (by simp only [eqLK, Bool.and_eq_true]; exact ⟨hk, hw⟩) hka hkb ra rb hr
          exact ⟨max fuel (max Ne1 Ne2), fun f hf => by
            simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega),
              Inox.Bridge.value_eq_fuel hO hC.noEq f fuel, h']⟩
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case eqKept a a' b b' k hk ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        split at hs
        · cases hs
        · next hr =>
          have h' := eqK_stuck hO hC.eqKinds hC.eqSrc
            (fun h => vh_eq hO hC.ctorInj hC.eqKinds hC.eqSrc hC.noEq h) k hk hka hkb ra rb hr
          exact ⟨max fuel (max Ne1 Ne2), fun f hf => by
            simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega),
              Inox.Bridge.value_eq_fuel hO hC.noEq f fuel, h']⟩
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case andGuard a a' c' b b' ha hc hb iha ihc ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_andA] at hs
    cases hb0 : feval_boolA A noGraph O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs
      cases ca
      · simp at hs
      · simp only [dite_true] at hs
        obtain ⟨mc, hmc⟩ := bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
          (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
        cases hb1 : feval_boolA A noGraph O Ps fuel env b with
        | Ok cb => simp only [hb1] at hs; cases cb <;> simp [] at hs
        | Stuck =>
          obtain ⟨m1, hm1⟩ := bool_same (okAny hb Bf env env' hΓ hTy fuel hfn)
            (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hb1 (by simp)
          refine ⟨max m0 (max mc m1), fun f hf => ?_⟩
          have hIf : feval_bool G O P f env' (.IfExpr c' b' (.BooleanLiteral false)) = .Stuck := by
            have h2 := hm1 f (by omega)
            rw [feval_boolA] at h2 ⊢
            rw [fevalA, hmc f (by omega)]
            simpa using h2
          simp only [peelK, peel, fevalA, feval_andA, hm0 f (by omega), dite_true, hIf]
        | OutOfFuel => simp only [hb1] at hs; cases hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_andA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case callG f g ks k tps tps' es es' hf hk hks ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hcall : fcall noGraph O Ps fuel f tps (env_types env) vs = .Stuck := by
        simp only [fevalA, hvsC] at hsC; exact hsC
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      have hvs' : vs' = vs := vks_primLike_eq hks hHas hvrs
      subst hvs'
      obtain ⟨gg, hgg, hggs⟩ := hGFS f g ks k hf fuel tps (env_types env) vs' hHas hcall
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [peelK, peel, fevalA, es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      refine ⟨max m 1, fun f' hf' => ?_⟩
      simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f' (by omega)))]
    · cases hs
  case dropAssume p a a' k hnp ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs; simp [LSig.at, hSP] at hnp
  case dropPropAssume p a a' k hnp ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs; simp [LSig.at, hSP] at hnp
  case letLet x x' a a' b b' ka k hfr ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := st_of (ihb Bf _ _ (envOk_letLet hΓ hfr hka ra)
        (tyOk_types hTy (by cases env; rfl)) fuel hfn hs)
      exact ⟨max m (max fuel Ne1), fun f hf => by
        simp only [fevalA, e1 f (by omega)]; exact hm f (by omega)⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hsa)
      exact ⟨m, fun f hf => by simp only [fevalA, hm f hf]⟩
    · cases hs
  case valTyp t kk k tpt e x' e' hp ht hx h ihx ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := st_of (ihx Bf env env' hΓ hTy fuel hfn hs)
    exact ⟨m, fun f hf => by
      rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
      simp [fevalA, feval_boolA, feval_listA, hm f hf]⟩
  case appTyp t kk k tpt f x' e' es ht hx h ihx ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    have hs0 := hs
    simp only [fevalA] at hs0
    split at hs0
    · next w hw =>
      obtain ⟨hk2, w', rw', Ne2, -, e2⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn w hw
      obtain ⟨gt, hgt, hgtv⟩ := hLamC.typ t kk ht
      obtain ⟨m, hm⟩ := st_of (ih Bf env env' hΓ hTy fuel hfn hs)
      refine ⟨max 1 (max m (max fuel Ne2)), fun f' hf' => ?_⟩
      have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [x']) = .Ok (.BoolV true) := by
        simp only [fevalA, feval_listA, e2 f' (by omega)]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
        exact hgtv w w' hk2 rw'
      simp [fevalA, feval_boolA, ecnd, hm f' (by omega)]
    · next hsf =>
      obtain ⟨m, hm⟩ := st_of (ihx Bf env env' hΓ hTy fuel hfn hsf)
      exact ⟨m, fun f' hf' => by simp [fevalA, feval_boolA, feval_listA, hm f' hf']⟩
    · cases hs0
  case unintRes f c g t ks k k' tpt tps' tpc es es2 e' hu hg ht ha h iha ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnS f c g hu
    have ey : ∀ f', 0 < f' → feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      intro f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval O Ps fuel f vs = .Stuck := by
        rw [← feval_unint hO hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k' vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have hes := eval_tuple_inv (e1 f' (by omega))
      have hgs : feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es2)) = .Stuck := by
        simp only [fevalA, feval_listA, ey f' (by omega), hes]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggs
      simp [fevalA, feval_boolA, feval_listA, hgs]
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      refine ⟨max m 1, fun f' hf' => ?_⟩
      have hgs : feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es2)) = .Stuck := by
        simp only [fevalA, feval_listA, ey f' (by omega),
          tuple_stuck.mp (peelK_stuck (hm f' (by omega)))]
      simp [fevalA, feval_boolA, feval_listA, hgs]
    · cases hs
  case tdSel e e' i c f' fs ks k he hc hf hk ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next t ht =>
      obtain ⟨hh, t', rt, Ne1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn t ht
      cases hh with
      | tupd hh =>
      simp only at hs
      exact absurd hs (nth_has_ok hh hk)
    · next hse =>
      obtain ⟨m, hm⟩ := st_of (ihe Bf env env' hΓ hTy fuel hfn hse)
      exact ⟨m, fun f hf => by simp only [fevalA, hm f hf]⟩
    · cases hs
  case tdMk c fs ks es es' tps' ha hc iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hs
    exact ⟨m, fun f hf => by
      simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
  case unintRefTyp Γ f c g r t xs ks k0 tps' tpc tps2 tpc2 tpt es es' es2 ps' pred m hu hg hr ht
      ha ha2 hp hgn hgl hgt iha iha2 _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnS f c g hu
    have ey : ∀ tpc, ∀ f', 0 < f' →
        feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      intro tpc f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    -- the call gets stuck, whichever lowering of the arguments it is at
    have key : ∀ tps' tpc es'', Lowers (S.at Θ) Γ (.Tuple es) (.Tuple es'') (.tuple ks) →
        (feval_listA A noGraph O Ps fuel env es = .Stuck → ∃ m, ∀ f', m ≤ f' →
          feval G O P f' env' (peelK (.tuple ks) (.Tuple es'')) = .Stuck) →
        ∃ m, ∀ f', m ≤ f' → feval_list G O P f' env' es'' ≠ .OutOfFuel ∧ feval G O P f' env'
          (.FunctionInvocation g tps' (.FunctionInvocation c tpc [] :: es'')) = .Stuck := by
      intro tps' tpc es'' ha iha
      split at hs
      · next vs hvs =>
        have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
          Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
        have hu' : unintEval O Ps fuel f vs = .Stuck := by
          rw [← feval_unint hO hvsC]; exact hsC
        have hUS' := hUS fuel vs hu'
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
        refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
        have es := eval_tuple_inv (e1 f' (by omega))
        refine ⟨by rw [es]; simp, ?_⟩
        simp only [fevalA, feval_listA, ey _ f' (by omega), es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggs
      · next hsl =>
        obtain ⟨m, hm⟩ := iha hsl
        refine ⟨max m 1, fun f' hf' => ?_⟩
        have es := tuple_stuck.mp (peelK_stuck (hm f' (by omega)))
        refine ⟨by rw [es]; simp, ?_⟩
        simp only [fevalA, feval_listA, ey _ f' (by omega), es]
      · cases hs
    obtain ⟨m1, h1⟩ := key tps' tpc es' ha fun h =>
      iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr h)
    obtain ⟨m2, h2⟩ := key tps2 tpc2 es2 ha2 fun h =>
      iha2 Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr h)
    -- the arguments that the calls of the typing symbols pass over have values
    have hfree : ∀ ps : List (Expr × Expr), (∀ p ∈ ps, Lowers (S.at Θ) Γ p.1 p.2 .any) →
        (∀ p ∈ ps, TotalK Γ p.1 .any) →
        ∃ m, ∀ f', m ≤ f' → ∀ p ∈ ps, ∃ v, feval G O P f' env' p.2 = .Ok v := by
      intro ps
      induction ps with
      | nil => exact fun _ _ => ⟨0, fun _ _ p hp => by cases hp⟩
      | cons p ps ih =>
        intro hL hT
        obtain ⟨m, hm⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
          (fun q hq => hT q (List.mem_cons_of_mem _ hq))
        obtain ⟨v, hv, -⟩ := total_ok (A := A) (G := noGraph) (O := O) (P := Ps)
          (envOk_all hΓ).has (hT p List.mem_cons_self) fuel
        obtain ⟨-, v', -, Ne, -, e⟩ :=
          (both n (hL p List.mem_cons_self)).1 Bf env env' hΓ hTy fuel hfn v hv
        refine ⟨max m (max fuel Ne), fun f' hf' q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨v', e f' (by omega)⟩
        · exact hm f' (by omega) q hq
    have hpt : (S.at Θ).isPartial = true := by simp [LSig.at, hSP]
    obtain ⟨m3, h3⟩ := hfree _ (hgl hpt) (hgt hpt)
    refine ⟨max (max m1 m2) (max m3 1), fun f' hf' => ?_⟩
    simp only [peelK, peel]
    refine assume_guarded_stuck (fun ts hts => ?_) ?_ (h1 f' (by omega)).2
    · refine guard_settles (by omega) ((hRef f xs r pred hr c g ks k0 hu hg).1 ts hts) (hgn hpt)
        (fun p hp => h3 f' (by omega) p ?_) (h1 f' (by omega)).1
      rw [hts]; exact hp
    · rw [feval_boolA]
      simp only [fevalA]
      rw [feval_andA, feval_boolA]
      simp only [fevalA, feval_listA] at h2 ⊢
      simp only [(h2 f' (by omega)).2]
  case unintTyp f c g t k0 tpt tpc es e' hu ht h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, hty, -⟩ := hUnS f c g hu
    obtain ⟨gt, hgt, hgtv⟩ := hty t ht
    refine ⟨max m 1, fun f' hf' => ?_⟩
    have ey : feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have ecnd : feval G O P f' env' (.FunctionInvocation t tpt [.FunctionInvocation c tpc []]) =
        .Ok (.BoolV true) := by
      simp only [fevalA, feval_listA, ey]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgt]
      exact hgtv
    simp [peelK, peel, fevalA, feval_boolA, ecnd, peelK_stuck (hm f' (by omega))]
  case int _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bool _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bvLit _ _ _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bvSignedLit _ _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case charLit _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case unitLit =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bvLitW _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case bvSignedLitW _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case strLit _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case strLitS _ _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case strConcatS h _ _ ih _ _ => exact ih
  case substrS h _ ih _ => exact ih
  case fpLit _ _ _ _ =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case rmLit m =>
    intro Bf env env' hΓ hTy fuel hfn hs
    cases m <;> simp only [rmExpr, fevalA] at hs
    all_goals cases hs
  case notAndNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp [fevalA, feval_boolA, feval_andA] at hs
  case andNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp [fevalA, feval_andA] at hs
  case orNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp [fevalA, feval_orA] at hs
  case tupleNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp [fevalA, feval_listA] at hs
  case var x y k hx =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨w, h1, -⟩ := hΓ _ _ _ hx
    simp only [fevalA, h1] at hs
    cases hs
  case frac n d =>
    intro Bf env env' hΓ hTy fuel hfn hs
    exact ⟨0, fun f _ => by simp only [peelK, peel]; simp only [fevalA] at hs ⊢; exact hs⟩
  case error e' k he =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨x, rfl⟩ := he (by simpa [LSig.at] using hSP)
    exact ⟨0, fun f _ => by cases k <;> simp [peelK, peel, fevalA, feval_boolA]⟩
  case weaken e e' k k' _ hsk ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_sub hsk]
    exact ih Bf env env' hΓ hTy fuel hfn hs
  case plus a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case minus a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case times a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case div a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case rem a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case mod a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case lt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case gt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case le a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case ge a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case plusInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim (id ra) (has_isPrim_int hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim (id rb) (has_isPrim_int hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case minusInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim (id ra) (has_isPrim_int hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim (id rb) (has_isPrim_int hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case timesInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim (id ra) (has_isPrim_int hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim (id rb) (has_isPrim_int hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case divInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim (id ra) (has_isPrim_int hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim (id rb) (has_isPrim_int hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case modInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim (id ra) (has_isPrim_int hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim (id rb) (has_isPrim_int hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case remInt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim (id ra) (has_isPrim_int hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim (id rb) (has_isPrim_int hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case bin a a' b b' o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_bin] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel_bin, feval_bin, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel_bin, feval_bin, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel_bin, feval_bin, peelK_stuck (hm f hf)]⟩
    · cases hs
  case uminus a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      exact ⟨max fuel Ne1, fun f hf => by simp only [peelK, peel, fevalA, e1 f (by omega)]; exact hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case uminusInt a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim (id ra) (has_isPrim_int hka)] at e1
      exact ⟨max fuel Ne1, fun f hf => by simp only [peelK, peel, fevalA, e1 f (by omega)]; exact hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case ratNeg a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim (id ra) (has_isPrim_real hka)] at e1
      exact ⟨max fuel Ne1, fun f hf => by simp only [peelK, peel, fevalA, e1 f (by omega)]; exact hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case un a a' o ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      exact ⟨max fuel Ne1, fun f hf => by simp only [peelK, peel_un, feval_un, e1 f (by omega)]; exact hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel_un, feval_un, peelK_stuck (hm f hf)]⟩
    · cases hs
  case letIn x a a' b e' ka k ha hb ht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      exact ihb (max (max fuel Bf) (max fuel Ne1)) _ env'
        (envOk_letIn (envOk_mono hΓ (by omega)) hka ra (fun f hf => e1 f (by omega)))
        (tyOk_types hTy (by cases env; rfl)) fuel hfn hs
    · next hsa => exact absurd hsa (total_not_stuck (envOk_all hΓ) (ht hSP) fuel)
    · cases hs
  case letDrop x a b e' k hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · exact ihb Bf _ env' (envOk_letDrop hΓ) (tyOk_types hTy (by cases env; rfl)) fuel hfn hs
    · next hsa => exact absurd hsa (total_not_stuck (envOk_all hΓ) (ht hSP) fuel)
    · cases hs
  case ite c c' a a' b b' k hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_ite]
    simp only [fevalA] at hs
    have hbs := fun {r : Result Bool} (h : feval_boolA A noGraph O Ps fuel env c = r)
      (hr : r ≠ .OutOfFuel) => bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) h hr
    cases hb0 : feval_boolA A noGraph O Ps fuel env c with
    | Ok cb =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      simp only [hb0] at hs
      cases cb
      · simp only [Bool.false_eq_true, dite_false] at hs
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hs
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), Bool.false_eq_true, dite_false]; exact hm f (by omega)⟩
      · simp only [dite_true] at hs
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hs
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), dite_true]; exact hm f (by omega)⟩
    | Stuck =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case assume p p' a a' k hp ha ihp iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    have hbs := fun {r : Result Bool} (h : feval_boolA A noGraph O Ps fuel env p = r)
      (hr : r ≠ .OutOfFuel) => bool_same (okAny hp Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihp Bf env env' hΓ hTy fuel hfn h)) h hr
    cases hb0 : feval_boolA A noGraph O Ps fuel env p with
    | Ok cb =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      simp only [hb0] at hs
      cases cb
      · exact ⟨m0, fun f hf => by simp only [fevalA, hm0 f hf, Bool.false_eq_true, dite_false]⟩
      · simp only [dite_true] at hs
        obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hs)
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), dite_true]; exact hm f (by omega)⟩
    | Stuck =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case not a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hb0 : feval_boolA A noGraph O Ps fuel env a with
    | Ok cb => simp only [hb0] at hs; cases hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case implies a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hb0 : feval_boolA A noGraph O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs
      cases ca
      · simp at hs
      · simp only [dite_true] at hs
        cases hb1 : feval_boolA A noGraph O Ps fuel env b with
        | Ok cb => simp only [hb1] at hs; cases hs
        | Stuck =>
          obtain ⟨m1, hm1⟩ := bool_same (okAny hb Bf env env' hΓ hTy fuel hfn)
            (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hb1 (by simp)
          exact ⟨max m0 m1, fun f hf => by
            simp only [peelK, peel, fevalA, hm0 f (by omega), hm1 f (by omega), dite_true]⟩
        | OutOfFuel => simp only [hb1] at hs; cases hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case notTrue a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn)
      (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h))
      (r := .Stuck) (by rw [feval_boolA, hs]) (by simp)
    exact ⟨m0, fun f hf => by simp [peelK, peel, fevalA, feval_boolA, hm0 f hf]⟩
  case implTrue a b e' h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m0, hm0⟩ := bool_same (okAny h Bf env env' hΓ hTy fuel hfn)
      (fun h => st_of (ih Bf env env' hΓ hTy fuel hfn h))
      (r := .Stuck) (by rw [feval_boolA, hs]) (by simp)
    exact ⟨m0, fun f hf => by simp [peelK, peel, fevalA, feval_boolA, hm0 f hf]⟩

  case andCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_andA] at hs
    cases hb0 : feval_boolA A noGraph O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs
      cases ca
      · simp at hs
      · simp only [dite_true] at hs
        obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn (by simp only [fevalA]; exact hs)
        exact ⟨max m0 m, fun f hf => by
          have h1 := hm f (by omega)
          simp only [peelK, peel, fevalA] at h1
          simp only [peelK, peel, fevalA, feval_andA, hm0 f (by omega), dite_true]; exact h1⟩
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_andA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case orCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_orA] at hs
    cases hb0 : feval_boolA A noGraph O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs
      cases ca
      · simp only [Bool.false_eq_true, dite_false] at hs
        obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn (by simp only [fevalA]; exact hs)
        exact ⟨max m0 m, fun f hf => by
          have h1 := hm f (by omega)
          simp only [peelK, peel, fevalA] at h1
          simp only [peelK, peel, fevalA, feval_orA, hm0 f (by omega), Bool.false_eq_true,
            dite_false]; exact h1⟩
      · simp at hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_orA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case notAndCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => and_bool (by simpa only [fevalA] using hv))
    simp only [fevalA, feval_andA] at hs'
    cases hb0 : feval_boolA A noGraph O Ps fuel env a with
    | Ok ca =>
      simp only [hb0] at hs'
      cases ca
      · simp at hs'
      · simp only [dite_true] at hs'
        obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, feval_boolA, hs'])
        obtain ⟨v', hv', B, e1⟩ := okAny ha Bf env env' hΓ hTy fuel hfn (.BoolV false)
          (by simp [fevalA, hb0])
        rw [vr_bool hv'] at e1
        exact ⟨max m B, fun f hf => by
          have h1 := hm f (by omega)
          simp only [peelK, peel, fevalA] at h1
          simp only [peelK, peel, fevalA, feval_orA, bool_of_ok (e1 f (by omega)),
            Bool.false_eq_true, dite_false]; exact h1⟩
    | Stuck =>
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, hb0]))
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_orA, bool_of_stuck (hm f hf)]⟩
    | OutOfFuel => simp only [hb0] at hs'; cases hs'
  case implOr a b na b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hb0 : feval_boolA A noGraph O Ps fuel env a with
    | Ok ca =>
      simp only [hb0] at hs
      cases ca
      · simp at hs
      · simp only [dite_true] at hs
        obtain ⟨v', hv', B, e1⟩ := okAny ha Bf env env' hΓ hTy fuel hfn (.BoolV false)
          (by simp [fevalA, hb0])
        rw [vr_bool hv'] at e1
        cases hb1 : feval_boolA A noGraph O Ps fuel env b with
        | Ok cb => simp only [hb1] at hs; cases hs
        | Stuck =>
          obtain ⟨m1, hm1⟩ := bool_same (okAny hb Bf env env' hΓ hTy fuel hfn) (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hb1 (by simp)
          exact ⟨max B m1, fun f hf => by
            simp only [peelK, peel, fevalA, feval_orA, bool_of_ok (e1 f (by omega)),
              Bool.false_eq_true, dite_false, hm1 f (by omega)]⟩
        | OutOfFuel => simp only [hb1] at hs; cases hs
    | Stuck =>
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, hb0]))
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_orA, bool_of_stuck (hm f hf)]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case iteOr c a nc a' hh hc ha ihc iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hb0 : feval_boolA A noGraph O Ps fuel env c with
    | Ok cc =>
      simp only [hb0] at hs
      cases cc
      · simp at hs
      · simp only [dite_true] at hs
        obtain ⟨v', hv', B, e1⟩ := okAny hc Bf env env' hΓ hTy fuel hfn (.BoolV false)
          (by simp [fevalA, hb0])
        rw [vr_bool hv'] at e1
        obtain ⟨m1, hm1⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hs)
        exact ⟨max B m1, fun f hf => by
          simp only [peelK, peel, fevalA, feval_orA, bool_of_ok (e1 f (by omega)),
            Bool.false_eq_true, dite_false, bool_of_stuck (hm1 f (by omega))]⟩
    | Stuck =>
      obtain ⟨m, hm⟩ := st_of (ihc Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, hb0]))
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_orA, bool_of_stuck (hm f hf)]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case iteOrElse c b c' b' hh hc hb ihc ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    have hbs := fun {r : Result Bool} (h : feval_boolA A noGraph O Ps fuel env c = r)
      (hr : r ≠ .OutOfFuel) => bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) h hr
    cases hb0 : feval_boolA A noGraph O Ps fuel env c with
    | Ok cc =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      simp only [hb0] at hs
      cases cc
      · simp only [Bool.false_eq_true, dite_false] at hs
        obtain ⟨m1, hm1⟩ := st_of (ihb Bf env env' hΓ hTy fuel hfn hs)
        exact ⟨max m0 m1, fun f hf => by
          simp only [peelK, peel, fevalA, feval_orA, hm0 f (by omega),
            Bool.false_eq_true, dite_false, bool_of_stuck (hm1 f (by omega))]⟩
      · simp at hs
    | Stuck =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_orA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case notImpl a b a' nb ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => impl_bool hv)
    simp only [fevalA] at hs'
    cases hb0 : feval_boolA A noGraph O Ps fuel env a with
    | Ok ca =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      simp only [hb0] at hs'
      cases ca
      · simp at hs'
      · simp only [dite_true] at hs'
        cases hb1 : feval_boolA A noGraph O Ps fuel env b with
        | Ok cb => simp only [hb1] at hs'; cases hs'
        | Stuck =>
          obtain ⟨m1, hm1⟩ := st_of (ihb Bf env env' hΓ hTy fuel hfn (by simp only [fevalA, hb1]))
          exact ⟨max m0 m1, fun f hf => by
            simp only [peelK, peel, fevalA, feval_andA, hm0 f (by omega), dite_true,
              bool_of_stuck (hm1 f (by omega))]⟩
        | OutOfFuel => simp only [hb1] at hs'; cases hs'
    | Stuck =>
      obtain ⟨m0, hm0⟩ := bool_same (okAny ha Bf env env' hΓ hTy fuel hfn) (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, feval_andA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs'; cases hs'
  case notGt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => cmp_bool (.inl hv))
    simp only [fevalA] at hs'
    split at hs'
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs'
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        refine ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]
        revert hs'
        simp only [arith_le]
        cases arith_lt va vb <;> cases arith_lt vb va <;> simp
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs'
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs'
  case notGe a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => cmp_bool (.inr (.inl hv)))
    simp only [fevalA] at hs'
    split at hs'
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs'
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        refine ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]
        revert hs'
        simp only [arith_le]
        cases arith_lt va vb <;> cases arith_lt vb va <;> simp
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs'
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs'
  case notLt a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => cmp_bool (.inr (.inr (.inl hv))))
    simp only [fevalA] at hs'
    split at hs'
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs'
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        refine ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]
        revert hs'
        simp only [arith_le]
        cases arith_lt va vb <;> cases arith_lt vb va <;> simp
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs'
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs'
  case notLe a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hs' := not_stuck_of hs (fun v hv => cmp_bool (.inr (.inr (.inr hv))))
    simp only [fevalA] at hs'
    split at hs'
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ((vk_opK _).mp ra) (has_isPrim_opK hSP hka)] at e1
      split at hs'
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim ((vk_opK _).mp rb) (has_isPrim_opK hSP hkb)] at e2
        refine ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega)]
        revert hs'
        simp only [arith_le]
        cases arith_lt va vb <;> cases arith_lt vb va <;> simp
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs'
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs'
  case binSigned a a' b b' o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_bin] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ra (has_isPrim_prim hka)] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim rb (has_isPrim_prim hkb)] at e2
        obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
        have eb := unsigned_of e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, peel_bin, feval_bin, ea f (by omega), eb f (by omega)]
          exact bin_signed_stuck hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, peel_bin, feval_bin, ea f (by omega),
            peel_stuck (e := b') (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, peel_bin, feval_bin, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case binSignedW a a' b b' w o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_bin] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ra (has_isPrim_bv hka)] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      have ea := unsigned_of e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim rb (has_isPrim_bv hkb)] at e2
        obtain ⟨wb, xb, rfl, _⟩ := toSigned_inv (e2 _ (Int.le_refl _))
        have eb := unsigned_of e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel, peel_bin, feval_bin, ea f (by omega), eb f (by omega)]
          exact bin_signed_stuck hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, peel_bin, feval_bin, ea f (by omega),
            peel_stuck (e := b') (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, peel_bin, feval_bin, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case unSigned a a' o ho ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ra (has_isPrim_prim hka)] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, peel_un]
        rw [feval_un, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case unSignedW a a' u o ho ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ra (has_isPrim_bv hka)] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, peel_un]
        rw [feval_un, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case narrowSigned a a' u v ha hw hv iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [show Expr.BVNarrowingCast a v = (BvUn.narrow v).e a from rfl, feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ra (has_isPrim_prim hka)] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel]
        rw [show Expr.BVNarrowingCast a' v = (BvUn.narrow v).e a' from rfl, feval_un, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case narrowSignedW a a' u v ha hv hvu iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [show Expr.BVNarrowingCast a v = (BvUn.narrow v).e a from rfl, feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ra (has_isPrim_bv hka)] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel]
        rw [show Expr.BVNarrowingCast a' v = (BvUn.narrow v).e a' from rfl, feval_un, peel_stuck (e := a') (hm f hf)]⟩
    · cases hs
  case binW a a' b b' w o ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_bin] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ra (has_isPrim_bv hka)] at e1
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        rw [vr_prim rb (has_isPrim_bv hkb)] at e2
        exact ⟨max (max fuel Ne1) (max fuel Ne2), fun f hf => by
          simp only [peelK, peel_bin, feval_bin, e1 f (by omega), e2 f (by omega)]; exact hs⟩
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel_bin, feval_bin, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel_bin, feval_bin, peelK_stuck (hm f hf)]⟩
    · cases hs
  case unW a a' u v o hv ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [feval_un] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      cases hka
      exact absurd hs (un_bvv _ _ _ _)
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel_un, feval_un, peelK_stuck (hm f hf)]⟩
    · cases hs
  case neutral e e' w n o hn h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn hs
    exact ⟨m, fun f hf => by simp only [peelK, peel_bin, feval_bin, peelK_stuck (hm f hf)]⟩
  case neutralSigned e e' w n o hn h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn hs
    exact ⟨m, fun f hf => by
      simp only [peelK, peel, peel_bin, feval_bin, peel_stuck (e := e') (hm f hf)]⟩
  case pullIte e c' a' b' k h ih => exact ih
  case sbvOf a a' w ha iha => exact iha
  case ofSbv a a' w ha iha => exact iha
  case bvTyped e e' s w h ht ih => exact ih
  case resign e e' h hso ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn hs
    exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
  case toUnsigned a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      rw [vr_prim ra (has_isPrim_prim hka)] at e1
      obtain ⟨wa, xa, rfl, _⟩ := toSigned_inv (e1 _ (Int.le_refl _))
      cases hs
    · next hsa => exact iha Bf env env' hΓ hTy fuel hfn hsa
    · cases hs
  case toSigned a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      have he : sK (S.at Θ) w = .bv false w := by simp [sK, LSig.at, hSP]
      rw [he] at hka
      cases hka
      cases hs
    · next hsa => exact iha Bf env env' hΓ hTy fuel hfn hsa
    · cases hs
  case int2bv a a' w s ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · cases hs
    · next hsi =>
      rw [feval_intA] at hsi
      split at hsi
      · next va hva =>
        obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
        cases hka; cases hsi
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, int_of_stuck (peelK_stuck (hm f hf))]⟩
      · cases hsi
    · cases hs
  case int2bvSigned a a' w ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · cases hs
    · next hsi =>
      rw [feval_intA] at hsi
      split at hsi
      · next va hva =>
        obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
        cases hka; cases hsi
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, int_of_stuck (peelK_stuck (hm f hf))]⟩
      · cases hsi
    · cases hs
  case bv2int a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨v', hv', B, e1⟩ := okAny ha Bf env env' hΓ hTy fuel hfn va hva
      refine ⟨B, fun f hf => ?_⟩
      simp only [peelK, peel, fevalA, e1 f hf]
      cases hv' <;> exact hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case forallQ ps ps' ks b b' hT hnr hb ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propNot a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propImplies a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propEquals a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propIf c c' a a' b b' hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propAndNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propOrNil =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propAndCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propOrCons a a' es es' ha hr iha ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case propAssume p p' a a' k hp ha ihp iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next hc =>
      have hc' := hAs hp Bf env env' hΓ hTy true hc
      obtain ⟨m, hm⟩ := st_of (iha Bf env env' hΓ hTy fuel hfn hs)
      exact ⟨m, fun f hf => by simp only [fevalA, hc', hm f hf]⟩
    · next hc =>
      have hc' := hAs hp Bf env env' hΓ hTy false hc
      exact ⟨0, fun f hf => by simp only [fevalA, hc']⟩
    · cases hs
  case iteVar x c' a a' b b' k hc ha hb ihc iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_ite]
    simp only [fevalA] at hs
    have hbs := fun {r : Result Bool} (h : feval_boolA A noGraph O Ps fuel env (.Variable x) = r)
      (hr : r ≠ .OutOfFuel) => bool_same (okAny hc Bf env env' hΓ hTy fuel hfn)
        (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) h hr
    cases hb0 : feval_boolA A noGraph O Ps fuel env (.Variable x) with
    | Ok cb =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      simp only [hb0] at hs
      cases cb
      · simp only [Bool.false_eq_true, dite_false] at hs
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hs
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), Bool.false_eq_true, dite_false]; exact hm f (by omega)⟩
      · simp only [dite_true] at hs
        have hx := eval_bool_ok hb0
        simp only [fevalA] at hx
        obtain ⟨m, hm⟩ := iha Bf env env' (by
          intro z y k' hz
          unfold trueCtx at hz
          split at hz
          · next hzx =>
            subst hzx
            simp only [Option.some.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, rfl⟩ := hz
            exact ⟨_, hx, .bool true, _, .prim rfl, fun f _ => by simp [fevalA]⟩
          · exact hΓ z y k' hz) hTy fuel hfn hs
        exact ⟨max m0 m, fun f hf => by
          simp only [fevalA, hm0 f (by omega), dite_true]; exact hm f (by omega)⟩
    | Stuck =>
      obtain ⟨m0, hm0⟩ := hbs hb0 (by simp)
      exact ⟨m0, fun f hf => by simp only [fevalA, hm0 f hf]⟩
    | OutOfFuel => simp only [hb0] at hs; cases hs
  case plusZero a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        cases hka; cases hkb; simp [arith_plus] at hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case timesOne a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        cases hka; cases hkb; simp [arith_times] at hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case plusZeroId a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      have he : zeroK (S.at Θ) = .int := by simp [zeroK, LSig.at, hSP]
      rw [he] at hka
      cases hka; simp [arith_plus] at hs
    · next hsa => exact iha Bf env env' hΓ hTy fuel hfn hsa
    · cases hs
  case ratBin e e' a a' b b' h ho ha hb ih iha ihb => exact ih
  case tupSel e e' i he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next t ht =>
      obtain ⟨t', rt, B, e1⟩ := okAny he Bf env env' hΓ hTy fuel hfn t ht
      refine ⟨B, fun f hf => ?_⟩
      simp only [peelK, peel, fevalA, e1 f hf]
      cases rt with
      | tuple hs' => exact nth_vrs_stuck hs' hs
      | prim hp => exact hs
      | _ => rfl
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case tupSelK e e' i ks k he hk ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [peelK_plain (fun _ h => by cases h) (fun _ _ _ h => by cases h)]
    simp only [fevalA] at hs
    split at hs
    · next t ht =>
      obtain ⟨hh, t', rt, Ne1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn t ht
      obtain ⟨vs, rfl⟩ : ∃ vs, t = .TupleV vs := by cases hh <;> exact ⟨_, rfl⟩
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      simp only at hs
      refine ⟨max fuel Ne1, fun f hf => ?_⟩
      simp only [fevalA, e1 f (by omega)]
      exact nth_vks_stuck (vks_all hvks) hs
    · next hsa =>
      obtain ⟨m, hm⟩ := st_of (ihe Bf env env' hΓ hTy fuel hfn hsa)
      exact ⟨m, fun f hf => by simp only [fevalA, hm f hf]⟩
    · cases hs
  case tupAny ks es es' ha hp iha => exact iha
  case tupleCons e e' es es' k ks he hr ihe ihr =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hl := tuple_stuck.mp hs
    rw [feval_listA] at hl
    split at hl
    · next v hv =>
      obtain ⟨-, v', rv, Ne1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn v hv
      split at hl
      · cases hl
      · next hr' =>
        obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hr')
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          have h1 := tuple_stuck.mp (hm f (by omega))
          simp only [peelK, peel]
          rw [tuple_stuck, feval_listA, e1 f (by omega)]
          simp only [h1]⟩
      · cases hl
    · next hsa =>
      obtain ⟨m, hm⟩ := st_of (ihe Bf env env' hΓ hTy fuel hfn hsa)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel]
        rw [tuple_stuck, feval_listA, hm f hf]⟩
    · cases hl
  case tupleSel es i e e' k hi h ht ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hl : feval_listA A noGraph O Ps fuel env es with
    | Ok vs' =>
      simp only [hl] at hs
      exact absurd hs (nth_ok_of hl hi)
    | Stuck =>
      obtain ⟨a, ha, has⟩ := list_stuck hl
      rcases ht hSP a ha with rfl | hT
      · exact ih Bf env env' hΓ hTy fuel hfn has
      · exact absurd has (total_not_stuck (envOk_all hΓ) hT fuel)
    | OutOfFuel => simp only [hl] at hs; cases hs
  case strConcat a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next x hx =>
      obtain ⟨N1, h1⟩ := str_lift_ok oa hx
      split at hs
      · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := str_lift_stuck ob
          (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hsb
        exact ⟨max N1 m, fun f hf => by
          simp only [peelK, peel, fevalA, h1 f (by omega), hm f (by omega)]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := str_lift_stuck oa
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, hm f hf]⟩
    · cases hs
  case concatNil a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next x hx =>
      obtain ⟨N1, h1⟩ := str_lift_ok oa hx
      split at hs
      · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := str_lift_stuck ob
          (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hsb
        exact ⟨max N1 m, fun f hf => by
          simp only [peelK, peel]
          rw [fevalA, h1 f (by omega)]
          simp only []
          rw [feval_stringA, fevalA, hm f (by omega)]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := str_lift_stuck oa
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel]; rw [fevalA, hm f hf]⟩
    · cases hs
  case strLen a a' ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := str_lift_stuck oa
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, hm f hf]⟩
    · cases hs
  case substr a a' b b' c c' ha hb hc iha ihb ihc =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kint Bf env env' hΓ hTy fuel hfn
    have oc := okPrim hc kint Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next x hx =>
      obtain ⟨N1, h1⟩ := str_lift_ok oa hx
      split at hs
      · next i hi =>
        obtain ⟨N2, h2⟩ := int_lift_ok ob hi
        split at hs
        · split at hs <;> cases hs
        · next hsc =>
          obtain ⟨m, hm⟩ := int_lift_stuck oc
            (fun h => st_of (ihc Bf env env' hΓ hTy fuel hfn h)) hsc
          exact ⟨max (max N1 N2) m, fun f hf => by
            simp only [peelK, peel, fevalA, h1 f (by omega), h2 f (by omega), hm f (by omega)]⟩
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := int_lift_stuck ob
          (fun h => st_of (ihb Bf env env' hΓ hTy fuel hfn h)) hsb
        exact ⟨max N1 m, fun f hf => by
          simp only [peelK, peel, fevalA, h1 f (by omega), hm f (by omega)]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := str_lift_stuck oa
        (fun h => st_of (iha Bf env env' hΓ hTy fuel hfn h)) hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, hm f hf]⟩
    · cases hs
  case plusZeroReal a a' b b' d hd ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        cases hka with | real h1 => cases hkb with | real h2 =>
        simp [arith_plus, real, Int.ne_of_gt (Int.mul_pos h1.1 h2.1)] at hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case timesOneReal a a' b b' d hd ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        cases hka with | real h1 => cases hkb with | real h2 =>
        simp [arith_times, real, Int.ne_of_gt (Int.mul_pos h1.1 h2.1)] at hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case eq a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨N1, h1⟩ := oa va hva
      split at hs
      · next vb hvb =>
        obtain ⟨N2, h2⟩ := ob vb hvb
        split at hs
        · cases hs
        · next hr =>
          have hka := ((both n ha).1 Bf env env' hΓ hTy fuel hfn va hva).1
          have hr' : O.value_eq P fuel va vb = .Stuck := by
            rw [← hr]; cases hka with | prim hp => exact prim_value_eq hO P Ps fuel hp vb
          exact ⟨max N1 N2, fun f hf => by
            simp only [peelK, peel, fevalA, h1 f (by omega), h2 f (by omega),
              Inox.Bridge.value_eq_fuel hO hC.noEq f fuel, hr']⟩
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max N1 m, fun f hf => by
          simp only [peelK, peel, fevalA, h1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case eqConv a a' b b' k hk ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        split at hs
        · cases hs
        · next hr =>
          rw [hO.value_eq] at hr
          rcases hk with rfl | rfl
          · cases hka; cases hkb; simp at hr
          · cases hka; cases hkb; simp at hr
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case eqSigned a a' b b' ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have oa := okPrim ha kprim Bf env env' hΓ hTy fuel hfn
    have ob := okPrim hb kprim Bf env env' hΓ hTy fuel hfn
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨N1, h1⟩ := oa va hva
      have ha1 : ∀ f, N1 ≤ f → ∃ u, feval G O P f env' a' = .Ok u := fun f hf =>
        let ⟨_, _, hu, _⟩ := signed_ok (h1 f hf); ⟨_, hu⟩
      split at hs
      · next vb hvb =>
        obtain ⟨N2, h2⟩ := ob vb hvb
        split at hs
        · cases hs
        · next hr =>
          obtain ⟨_, _, -, rfl⟩ := signed_ok (h1 N1 (Int.le_refl _))
          obtain ⟨_, _, -, rfl⟩ := signed_ok (h2 N2 (Int.le_refl _))
          rw [hO.value_eq] at hr
          simp at hr
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max N1 m, fun f hf => by
          obtain ⟨u, hu⟩ := ha1 f (by omega)
          have hb' := peel_stuck (by simpa only [peelK, peel] using hm f (by omega))
          simp only [peelK, peel, fevalA, hu, hb']⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        have ha' := peel_stuck (by simpa only [peelK, peel] using hm f hf)
        simp only [peelK, peel, fevalA, ha']⟩
    · cases hs
  case adt c c' ks tps tps' es es' hc ha hp hni iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hni' : S.invs c = none := by simpa [LSig.at] using hni (by simpa [LSig.at] using hSP)
    obtain ⟨fs, hcf⟩ := hC.noInv hSP c c' hc hni'
    simp only [fevalA] at hs
    split at hs
    · rw [construct_of hcf] at hs; cases hs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
    · cases hs
  case adtData c c' s ks tps tps' es es' tps0 hc hk htp ha hp hni iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hni' : S.invs c = none := by simpa [LSig.at] using hni (by simpa [LSig.at] using hSP)
    obtain ⟨fs, hcf⟩ := hC.noInv hSP c c' hc hni'
    simp only [fevalA] at hs
    split at hs
    · rw [construct_of hcf] at hs; cases hs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
    · cases hs
  case adtInv c c' p fields B I J n0 ks k0 tps tps' es es' hc hv0 hI hi ha hk0 hp ht ihi iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      hC.inv c p fields B hv0
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      subst hPs
      rw [fconstructA] at hs
      simp only [hcs, hss] at hs
      have hI0 := fun (r : Result Value) (hB : fevalA A noGraph O
          (.Program fns cs ss is eqm ft) fuel (Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) B = r) =>
        (instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env) tps))
          (env1 := Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
          (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvs rfl n0 B I
            hI).symm.trans hB
      split at hs
      · next holds hcall =>
        obtain ⟨_, bs, hbs, hB⟩ := fcall_inv rfl hfun hcall
        simp only [bind_all, Result.Ok.injEq] at hbs
        subst hbs
        replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB)
        obtain ⟨hkI, w', r1, Ne1, -, e1⟩ := (both n hi).1 Bf env env' hΓ hTy fuel hfn _ hB
        rw [vr_prim r1 (by cases hkI; assumption)] at e1
        exact ⟨max fuel Ne1, fun f hf => by
          simp only [peelK, peel]
          exact assume_stuck (e1 f (by omega)) (fun b hb => by
            subst hb; cases b
            · rfl
            · simp at hs)⟩
      · next hcall =>
        obtain ⟨_, hb | ⟨bs, hbs, hB⟩⟩ := fcall_stuck_inv rfl hfun hcall
        · simp [bind_all] at hb
        simp only [bind_all, Result.Ok.injEq] at hbs
        subst hbs
        replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).stuck hB)
        obtain ⟨m, hm⟩ := ihi Bf env env' hΓ hTy fuel hfn hB
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_boolA, peelK_stuck (hm f hf)]⟩
      · cases hs
    · next hsl =>
      obtain ⟨a, ha', hsa⟩ := list_stuck hsl
      exact absurd hsa (total_not_stuck (envOk_all hΓ) (ht (by simpa [LSig.at] using hSP) a ha') fuel)
    · cases hs
  case isCtor e e' c c' hc he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨v', r, B1, e1⟩ := okAny he Bf env env' hΓ hTy fuel hfn va hva
      exact ⟨B1, fun f hf => by
        simp only [peelK, peel, fevalA, e1 f hf]; exact isCtor_stuck r c c' hs⟩
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case sel e e' f0 f0' hf he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨v', r, B1, e1⟩ := okAny he Bf env env' hΓ hTy fuel hfn va hva
      refine ⟨B1, fun f hf' => ?_⟩
      simp only [peelK, peel, fevalA, e1 f hf']
      cases r with
      | prim hp => cases va <;> simp [IsPrim] at hp ⊢
      | tuple _ => rfl
      | code _ _ => rfl
      | prop _ _ _ _ => rfl
      | set _ _ => rfl
      | map _ _ _ _ => rfl
      | @adt c c' tps tps' ws ws' hc hws =>
        obtain ⟨fs, fs', hS, hP, hfs⟩ := hC.ctor c c' hc
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        simp only [hcs] at hs
        simp only [hcs']
        exact select_lowered_stuck hC.fieldInj hfs hws hf hs
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf' => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf')]⟩
    · cases hs
  case selData e e' f0 f0' s0 k0 hf hk hpk he ihe =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨-, v', r, Ne1, -, e1⟩ := (both n he).1 Bf env env' hΓ hTy fuel hfn va hva
      refine ⟨max fuel Ne1, fun f hf' => ?_⟩
      simp only [peelK, peel, fevalA, e1 f (by omega)]
      replace r := (vk_data.mp r).1
      cases r with
      | prim hp => cases va <;> simp [IsPrim] at hp ⊢
      | tuple _ => rfl
      | code _ _ => rfl
      | prop _ _ _ _ => rfl
      | set _ _ => rfl
      | map _ _ _ _ => rfl
      | @adt c c' tps tps' ws ws' hc hws =>
        obtain ⟨fs, fs', hS, hP, hfs⟩ := hC.ctor c c' hc
        cases Ps with
        | Program fns cs ss is eqs _ =>
        cases P with
        | Program fns' cs' ss' is' eqs' _ =>
        obtain ⟨s, hcs⟩ := hS
        obtain ⟨s', tp0', eq0', hcs', _⟩ := hP
        simp only [hcs] at hs
        simp only [hcs']
        exact select_lowered_stuck hC.fieldInj hfs hws hf hs
    · next hsa =>
      obtain ⟨m, hm⟩ := ihe Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf' => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf')]⟩
    · cases hs
  case eqWrap a a' b b' c ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨-, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨-, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        obtain ⟨i, tpa, rfl, rfl⟩ := ra
        obtain ⟨j, tpb, rfl, rfl⟩ := rb
        split at hs
        · cases hs
        · next hr => rw [hO.value_eq] at hr; simp at hr
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case eqData a a' b b' s hs0 ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        obtain ⟨hkb, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        split at hs
        · cases hs
        · next hr =>
          obtain ⟨q, q1, -⟩ := vr_eq hO hC.ctorInj hC.eqKinds (hC.eqSrc s hs0) hC.noEq
            (fuel := fuel) (sizeOf va + 1) (Nat.lt_succ_self _) (k := .data s) hs0 hka hkb (vk_data.mp ra).1 (vk_data.mp rb).1
          rw [q1] at hr; cases hr
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case lam ps b c k hl args hvar hfreeA =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    cases hs
  case call f g ks k0 tps tps' es es' hf hi ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨tparams, params, params', body, body', hFS, hFP, hnd, hl1, hl2, hlow⟩ :=
      hF f g ks k0 hf
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨hpos, hb | ⟨bs, hbs, hbody⟩⟩ := fcall_stuck_inv rfl hFS hs
      · obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := params) (vs := vs)
          (by rw [hl1, (vks_length hvrs).2])
        rw [hbs] at hb; cases hb
      obtain ⟨bs', hbs', hl⟩ := bind_lowered hnd hl1 hl2 hHas hvrs hbs
      cases n with
      | zero => omega
      | succ m =>
      have hTyf : TyOk O (match S.finst f with
          | some θ => tparams.zip θ
          | none => []) (Env.Env (bind_types tparams tps (env_types env)) bs) := by
        rcases hfi : S.finst f with _ | θ
        · exact tyOk_nil _ _
        · exact tyOk_bind hO (tysAt_resolve hO hTy (hi θ hfi))
      obtain ⟨m2, hm2⟩ := ihn m (Nat.lt_succ_self m) hlow 0
        (Env.Env (bind_types tparams tps (env_types env)) bs)
        (Env.Env (bind_types [] tps' (env_types env')) bs') (envOk_params hl 0)
        hTyf (fuel - 1) (by omega) hbody
      refine ⟨max (max fuel Ne1) (m2 + 1), fun f' hf' => ?_⟩
      simp only [peelK, peel, fevalA, eval_tuple_inv (e1 f' (by omega))]
      rw [fcall_fun (hG f g ks k0 hf) hFP (by omega) _ _ hbs']
      exact peelK_stuck (hm2 (f' - 1) (by omega))
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
    · cases hs
  case inline f tps es e' k0 ps body hf h0 hl hb ht ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨tparams, hFS, -⟩ := hInl f ps body hf
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hpos, hb0 | ⟨bs, hbs, hbody⟩⟩ := fcall_stuck_inv rfl hFS hs
      · obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by rw [hl, list_length hvs])
        rw [hbs] at hb0; cases hb0
      have hE := envOk_inline (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
      have hTy0 : TyOk O Θ (Env.Env (bind_types tparams tps (env_types env)) bs) := by
        have h0' : Θ = [] := h0
        subst h0'; exact tyOk_nil _ _
      exact ihb Bf _ env' hE hTy0 (fuel - 1) (by omega) hbody
    · next hsl =>
      obtain ⟨a, ha', hsa⟩ := list_stuck hsl
      exact absurd hsa (total_not_stuck (envOk_all hΓ) (ht (by simpa [LSig.at] using hSP) a ha') fuel)
    · cases hs
  case inlineAt f tps θ es e' k0 ps tparams body m hf htp hθ hl hb ht =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨tparams', hFS, htp'⟩ := hInl f ps body hf
    have htp'' : tparams = tparams' := htp' tparams htp
    subst htp''
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hpos, hb0 | ⟨bs, hbs, hbody⟩⟩ := fcall_stuck_inv rfl hFS hs
      · obtain ⟨bs, hbs⟩ := bind_all_ok' (ids := ps) (vs := vs) (by rw [hl, list_length hvs])
        rw [hbs] at hb0; cases hb0
      have hE := envOk_inline (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
      have hTy0 : TyOk O (tparams.zip θ) (Env.Env (bind_types tparams tps (env_types env)) bs) :=
        tyOk_bind hO (tysAt_resolve hO hTy hθ)
      have hlow : Lowers (S.at (tparams.zip θ)) _ body e' k0 :=
        (lowers_sound _ m).1 _ _ _ _ hb
      cases n with
      | zero => omega
      | succ n0 =>
      exact ihn n0 (Nat.lt_succ_self n0) hlow Bf _ env' hE
        hTy0 (fuel - 1) (by omega) hbody
    · next hsl =>
      obtain ⟨a, ha', hsa⟩ := list_stuck hsl
      exact absurd hsa (total_not_stuck (envOk_all hΓ) (ht (by simpa [LSig.at] using hSP) a ha') fuel)
    · cases hs
  case beta ps b es e' k0 hb ht hl ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    cases env with
    | Env tys vars =>
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      simp only [capture, fapplyA] at hs
      split at hs
      · cases hs
      · next hpos =>
        split at hs
        · next bs hbs =>
          have hE := envOk_beta (b := b) hΓ hvs hbs
          exact ihb Bf _ env' hE hTy (fuel - 1) (by omega) hs
        · next hbs =>
          obtain ⟨bs, hb2⟩ := bind_all_ok' (ids := param_ids ps) (vs := vs)
            (by rw [list_length hvs, ← hl (by simpa [LSig.at] using hSP), pids_length])
          rw [hb2] at hbs; cases hbs
        · cases hs
    · next hsl =>
      obtain ⟨a, ha', hsa⟩ := list_stuck hsl
      exact absurd hsa (total_not_stuck (envOk_all hΓ) (ht (by simpa [LSig.at] using hSP) a ha') fuel)
    · cases hs
  case betaInl f tps ps b es e' k0 hf h0 hb ht hl ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨tparams, hFS, -⟩ := hInl f [] (.Lambda ps b) hf
    simp only [fevalA] at hs
    split at hs
    · next cl hcl =>
      split at hs
      · next vs hvs =>
        split at hcl
        · next ws hws =>
          obtain ⟨_, bs0, hbs0, hbody⟩ := fcall_inv rfl hFS hcl
          simp only [bind_all] at hbs0
          cases ws with
          | cons _ _ => simp at hbs0
          | nil =>
          simp only [Result.Ok.injEq] at hbs0
          subst hbs0
          simp only [fevalA, Result.Ok.injEq] at hbody
          subst hbody
          simp only [capture, fapplyA] at hs
          split at hs
          · cases hs
          · next hpos =>
            split at hs
            · next bs hbs =>
              have hE := envOk_betaInl (tys := bind_types tparams tps (env_types env)) hΓ hvs hbs
              have hTy0 : TyOk O Θ (Env.Env (bind_types tparams tps (env_types env))
                  (append_env bs [])) := by
                have h0' : Θ = [] := h0
                subst h0'; exact tyOk_nil _ _
              exact ihb Bf _ env' hE hTy0 (fuel - 1) (by omega) hs
            · next hbs =>
              obtain ⟨bs, hb2⟩ := bind_all_ok' (ids := param_ids ps) (vs := vs)
                (by rw [list_length hvs, ← hl (by simpa [LSig.at] using hSP), pids_length])
              rw [hb2] at hbs; cases hbs
            · cases hs
        · cases hcl
        · cases hcl
      · next hsl =>
        obtain ⟨a, ha', hsa⟩ := list_stuck hsl
        exact absurd hsa (total_not_stuck (envOk_all hΓ) (ht (by simpa [LSig.at] using hSP) a ha') fuel)
      · cases hs
    · next hscl =>
      split at hscl
      · next ws hws =>
        simp only [feval_listA, Result.Ok.injEq] at hws
        subst hws
        obtain ⟨_, hb0 | ⟨bs, hbs, hB⟩⟩ := fcall_stuck_inv rfl hFS hscl
        · simp [bind_all] at hb0
        · simp only [fevalA] at hB
          cases hB
      · simp [feval_listA] at *
      · cases hscl
    · cases hs
  case unintRef f c g r xs ks k0 tps' tpc es es' pred p' m hu hg hr ha hp hnp hug iha =>
    exact absurd hnp (by simp [LSig.at, hSP])
  case unintRefGuard f c g r xs ks k0 tps' tpc es es' pred p' m ts hu hg hr ha hp hnp hug iha =>
    exact absurd hnp (by simp [LSig.at, hSP])
  case app f f' g ks k0 tps' es es' hf hg ha ihf iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next w hw =>
      obtain ⟨hk, w', hr, Nf, -, h2⟩ := (both n hf).1 Bf env env' hΓ hTy fuel hfn w hw
      cases hk with
      | code hcd =>
      split at hs
      · next vs hvs =>
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        have hsC := (Inox.FMono.fapply_mono_allA hO hAle (Int.le_refl _) _ _).stuck hs
        obtain ⟨gg, hgg, hggs⟩ := hAppS g ks k0 hg w w' hcd (vk_code.mp hr).1
          (fun ps b env hw => by subst hw; exact vk_code_clo hr) vs vs' hHas hvrs fuel hsC
        refine ⟨max (max fuel (max Nf Ne1)) 1, fun f2 hf2 => ?_⟩
        have ey := h2 f2 (by omega)
        have es := eval_tuple_inv (e1 f2 (by omega))
        simp only [peelK, peel, fevalA, feval_listA, ey, es]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
        exact hggs
      · next hsl =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
        refine ⟨max (max fuel Nf) m, fun f2 hf2 => ?_⟩
        simp only [peelK, peel, fevalA, feval_listA, h2 f2 (by omega),
          tuple_stuck.mp (peelK_stuck (hm f2 (by omega)))]
      · cases hs
    · next hsf =>
      obtain ⟨m, hm⟩ := ihf Bf env env' hΓ hTy fuel hfn hsf
      exact ⟨m, fun f2 hf2 => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f2 hf2)]⟩
    · cases hs
  case appFn f f' h0 n0 ks k0 es es' hf hg hn ha ihf iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next w hw =>
      obtain ⟨hk, w', hr, Nf, -, h2⟩ := (both n hf).1 Bf env env' hΓ hTy fuel hfn w hw
      cases hk with
      | fn hcd =>
      split at hs
      · next vs hvs =>
        obtain ⟨j, qs, hr, rfl, hnd, hlen⟩ := hr
        obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
          (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
        obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
        have hsC := (Inox.FMono.fapply_mono_allA hO hAle (Int.le_refl _) _ _).stuck hs
        obtain ⟨gg, hgg, hggs⟩ := hAppS h0 ks k0 hg w _ hcd (vr_mono (codesAt_le CT h0 C) hr)
          (fun ps b env hw => by
            subst hw
            cases hr with
            | code hj hb => exact ⟨_, _, rfl, hj, hb⟩) vs vs' hHas hvrs fuel hsC
        have hl := vks_length hvrs
        refine ⟨max (max fuel (max Nf Ne1)) 2, fun f2 hf2 => ?_⟩
        have ey := h2 f2 (by omega)
        have es := eval_tuple_inv (e1 f2 (by omega))
        simp only [peelK, peel, fevalA, ey, es]
        rw [fapply_mkClo hgg hnd j (by omega) (by omega)]
        exact hggs
      · next hsl =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
        refine ⟨max (max fuel Nf) m, fun f2 hf2 => ?_⟩
        simp only [peelK, peel, fevalA, h2 f2 (by omega),
          tuple_stuck.mp (peelK_stuck (hm f2 (by omega)))]
      · cases hs
    · next hsf =>
      obtain ⟨m, hm⟩ := ihf Bf env env' hΓ hTy fuel hfn hsf
      exact ⟨m, fun f2 hf2 => by
        simp only [peelK, peel, fevalA, peelK_stuck (hm f2 hf2)]⟩
    · cases hs
  case unint f c g ks k0 tps' tpc es es' hu hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnS f c g hu
    have ey : ∀ f', 0 < f' → feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      intro f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval O Ps fuel f vs = .Stuck := by
        rw [← feval_unint hO hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [peelK, peel, fevalA, feval_listA, ey f' (by omega), es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      refine ⟨max m 1, fun f' hf' => ?_⟩
      simp only [peelK, peel, fevalA, feval_listA, ey f' (by omega),
        tuple_stuck.mp (peelK_stuck (hm f' (by omega)))]
    · cases hs
  case unintT f c g ks k0 tps θ tps' tpc es es' hu ht hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, hUS⟩ := hUnTS f θ c g hu
    have ey : ∀ f', 0 < f' → feval G O P f' env' (.FunctionInvocation c tpc []) = .Ok wc := by
      intro f' hf'
      simp only [fevalA, feval_listA]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
      exact hgcv
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEvalAt O Ps fuel f θ vs = .Stuck := by
        rw [← feval_unintAt (by rw [tysAt_resolve hO hTy ht, tysAt_erase ht]) hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      simp only [peelK, peel, fevalA, feval_listA, ey f' (by omega), es]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      exact hggs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      refine ⟨max m 1, fun f' hf' => ?_⟩
      simp only [peelK, peel, fevalA, feval_listA, ey f' (by omega),
        tuple_stuck.mp (peelK_stuck (hm f' (by omega)))]
    · cases hs
  case fpCmp c e s g tps a a' b b' hg ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [fevalA_cmp] at hs
    split at hs
    · next va hva =>
      obtain ⟨-, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨x, rfl, rfl⟩ := ra
      split at hs
      · next vb hvb =>
        obtain ⟨-, vb', rb, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        obtain ⟨y, rfl, rfl⟩ := rb
        refine ⟨max (max fuel (max Ne1 Ne2)) 2, fun f hf => ?_⟩
        simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega), e2 f (by omega)]
        rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
        exact hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel Ne1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega),
            peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case fpCls c e s g tps a a' hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rw [fevalA_cls] at hs
    split at hs
    · next va hva =>
      obtain ⟨-, va', ra, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨x, rfl, rfl⟩ := ra
      refine ⟨max (max fuel Ne1) 2, fun f hf => ?_⟩
      simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega)]
      rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
      exact hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case fpUn u e s g tps a a' hg hes ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases un_stuck hs with hsa | ⟨v, hv, hn⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case fpBin o e s g tps a a' b b' hg hes ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases bin_stuck hs with hsa | ⟨va, hva, hsb⟩ | ⟨va, vb, hva, hvb, hop⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
      exact ⟨max (max fuel Ne1) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      cases hka; cases hkb; simp [fp_binary] at hop
  case fpRUn u e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases run_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hn⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case fpRBin o e s g tps r r' a a' b b' hg hes hr ha hb ihr iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases rbin_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, va, hm0, hva, hsb⟩ |
      ⟨m0, va, vb, hm0, hva, hvb, hop⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
      exact ⟨max (max fuel (max Ne0 Ne1)) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega), e1 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      cases hka; cases hkb; simp [fp_binary] at hop
  case fpFma e s g tps r r' a a' b b' c c' hg hes hr ha hb hc ihr iha ihb ihc =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases fma_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, va, hm0, hva, hsb⟩ |
      ⟨m0, va, vb, hm0, hva, hvb, hsc⟩ | ⟨m0, va, vb, vc, hm0, hva, hvb, hvc, hneg⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
      exact ⟨max (max fuel (max Ne0 Ne1)) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega), e1 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨-, va', -, Ne1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨-, vb', -, Ne2, -, e2⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      obtain ⟨m, hm⟩ := ihc Bf env env' hΓ hTy fuel hfn hsc
      exact ⟨max (max fuel (max Ne0 (max Ne1 Ne2))) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega), e1 f (by omega),
          e2 f (by omega), peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hka, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨hkb, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
      obtain ⟨hkc, -⟩ := (both n hc).1 Bf env env' hΓ hTy fuel hfn vc hvc
      cases hka; cases hkb; cases hkc
      exact (hneg ⟨_, _, _, _, _, rfl, rfl, rfl⟩).elim
  case fpCast e s e2 s2 g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases cast_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hop⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; simp only [fp_cast] at hop; repeat (split at hop <;> try cases hop)
  case fpOfBv sg w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases cast_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hop⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      obtain ⟨y, rfl, -⟩ := bv_has hk
      simp [fp_cast] at hop
  case fpOfReal e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases cast_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hop⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; simp [fp_cast] at hop
  case fpFromBits sg e s g tps a a' hg hes ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases fromBits_stuck hs with hsa | ⟨v, hv, hn⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      obtain ⟨y, rfl, -⟩ := bv_has hk
      exact (hn _ _ rfl).elim
  case fpToReal e s g tps a a' hg ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases toReal_stuck hs with hsa | ⟨v, hv, hn⟩ | ⟨e1, s1, x, hv, hop⟩
    · obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
    · obtain ⟨-, va', ra, Ne1, -, e1'⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hv
      obtain ⟨x', hx', rfl⟩ := ra
      cases hx'
      refine ⟨max (max fuel Ne1) 2, fun f hf => ?_⟩
      simp only [peelK, peel, fevalA, feval_listA, e1' f (by omega)]
      rw [hMerge.2.2 g _ hg _ _ _ _ (by omega)]
      exact hop
  case fpToBvU w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases toBv_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hn⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case fpToBvS w e s g tps r r' a a' hg hes hr ha ihr iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases toBv_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hn⟩
    · rcases rm_stuck hrs with hrs | ⟨v, hv, hn⟩
      · obtain ⟨m, hm⟩ := ihr Bf env env' hΓ hTy fuel hfn hrs
        exact ⟨m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
      · obtain ⟨-, v', ⟨m1, hm1, -⟩, -⟩ := (both n hr).1 Bf env env' hΓ hTy fuel hfn v hv
        exact (hn _ hm1).elim
    · obtain ⟨-, vr', -, Ne0, -, e0⟩ :=
        (both n hr).1 Bf env env' hΓ hTy fuel hfn _ (feval_rmA_ok hm0)
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨max (max fuel Ne0) m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, e0 f (by omega),
          peelK_stuck (hm f (by omega))]⟩
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case fpToBvEnc w e s sg r a a' e' k0 hes ha h hrl iha ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    rcases toBv_stuck hs with hrs | ⟨m0, hm0, hsa⟩ | ⟨m0, v, hm0, hv, hn⟩
    · obtain ⟨m1, rfl⟩ := hrl (by simpa [LSig.at] using hSP)
      cases m1 <;> simp [rmExpr, feval_rmA, fevalA] at hrs
    · exact ih Bf env env' hΓ hTy fuel hfn (by simp only [fpToBvEnc, fevalA, feval_boolA, hsa])
    · obtain ⟨hk, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn v hv
      cases hk; exact (hn _ _ _ rfl).elim
  case member a a' t t' e hok ha ht iha iht =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next sv hsv =>
        replace hsv := setA_ok hsv
        obtain ⟨hks, sv', rs, -, -, -⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hsv
        obtain ⟨B, xs, rfl⟩ := has_setV (.inl hks)
        cases sv' <;> simp only [VK] at rs
        split at hs
        · cases hs
        · next hc =>
          obtain ⟨b, hb⟩ := so_contains hO (fuel := fuel) (hDom hok) (pw_dom (set_vh hks rs)) ⟨_, lk_vh hka ra⟩
          simp only [set_elems, hb] at hc
          cases hc
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inl ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case memberM a a' t t' e hok ha ht iha iht =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next sv hsv =>
        replace hsv := setA_ok hsv
        obtain ⟨hks, sv', rs, -, -, -⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hsv
        obtain ⟨B, xs, rfl⟩ := has_setV (.inr hks)
        cases sv' <;> simp only [VK] at rs
        cases hks with
        | mset hxs =>
        split at hs
        · cases hs
        · next hc =>
          obtain ⟨b, hb⟩ := so_contains hO (fuel := fuel) (hDom hok) (pm_dom (pm_vh hxs rs)) ⟨_, lk_vh hka ra⟩
          simp only [set_elems, hb] at hc
          cases hc
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inr ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setUnion a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inl hka)
      cases va' <;> simp only [VK] at ra
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV (.inl hkb)
        cases vb' <;> simp only [VK] at rb
        split at hs
        · cases hs
        · next hop =>
          obtain ⟨zs, hz⟩ := so_insert_all hO (fuel := fuel) (hDom hok) (pw_dom (set_vh hka ra)) (pw_dom (set_vh hkb rb))
          simp only [set_elems, hz] at hop
          cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inl ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inl ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setInter a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inl hka)
      cases va' <;> simp only [VK] at ra
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV (.inl hkb)
        cases vb' <;> simp only [VK] at rb
        split at hs
        · cases hs
        · next hop =>
          obtain ⟨zs, hz⟩ := so_filter hO (fuel := fuel) (hDom hok) (keep := true) (pw_dom (set_vh hkb rb)) (pw_dom (set_vh hka ra))
          simp only [set_elems, hz] at hop
          cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inl ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inl ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setDiff a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inl hka)
      cases va' <;> simp only [VK] at ra
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV (.inl hkb)
        cases vb' <;> simp only [VK] at rb
        split at hs
        · cases hs
        · next hop =>
          obtain ⟨zs, hz⟩ := so_filter hO (fuel := fuel) (hDom hok) (keep := false) (pw_dom (set_vh hkb rb)) (pw_dom (set_vh hka ra))
          simp only [set_elems, hz] at hop
          cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inl ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inl ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setUnionM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
      cases va' <;> simp only [VK] at ra
      cases hka with
      | mset hxa =>
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
        cases vb' <;> simp only [VK] at rb
        cases hkb with
        | mset hxb =>
        split at hs
        · cases hs
        · next hop =>
          obtain ⟨zs, hz⟩ := so_insert_all hO (fuel := fuel) (hDom hok) (pm_dom (pm_vh hxa ra)) (pm_dom (pm_vh hxb rb))
          simp only [set_elems, hz] at hop
          cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inr ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inr ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setInterM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
      cases va' <;> simp only [VK] at ra
      cases hka with
      | mset hxa =>
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
        cases vb' <;> simp only [VK] at rb
        cases hkb with
        | mset hxb =>
        split at hs
        · cases hs
        · next hop =>
          obtain ⟨zs, hz⟩ := so_filter hO (fuel := fuel) (hDom hok) (keep := true) (pm_dom (pm_vh hxb rb)) (pm_dom (pm_vh hxa ra))
          simp only [set_elems, hz] at hop
          cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inr ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inr ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setDiffM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
      cases va' <;> simp only [VK] at ra
      cases hka with
      | mset hxa =>
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
        cases vb' <;> simp only [VK] at rb
        cases hkb with
        | mset hxb =>
        split at hs
        · cases hs
        · next hop =>
          obtain ⟨zs, hz⟩ := so_filter hO (fuel := fuel) (hDom hok) (keep := false) (pm_dom (pm_vh hxb rb)) (pm_dom (pm_vh hxa ra))
          simp only [set_elems, hz] at hop
          cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inr ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inr ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case subsetM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sa hsa =>
      replace hsa := setA_ok hsa
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hsa
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
      cases va' <;> simp only [VK] at ra
      cases hka with
      | mset hxa =>
      split at hs
      · next sb hsb =>
        replace hsb := setA_ok hsb
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hsb
        obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
        cases vb' <;> simp only [VK] at rb
        cases hkb with
        | mset hxb =>
        split at hs
        · cases hs
        · next hop =>
          obtain ⟨zs, hz⟩ := so_subset hO (fuel := fuel) (hDom hok) (pm_dom (pm_vh hxb rb)) (pm_dom (pm_vh hxa ra))
          simp only [set_elems, hz] at hop
          cases hop
        · cases hs
      · next hst =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
          has_setV (.inr ((both n hb).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inr ((both n ha).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case foldSet t t' es es1' es' e T0 hok hf hT0 hTo h hf' h1 h2 hnp ih =>
    intro Bf env env' hΓ hTy fuel hfn hst
    exfalso
    have hv := hnp (by simpa [LSig.at] using hSP)
    obtain ⟨es2, hs2, hmem⟩ := flat_setArgs hf
    have hD : ∀ a ∈ es2, ∀ v, fevalA A noGraph O Ps fuel env a = .Ok v →
        ∃ v', VH S.kinds Cd S.ctors C e v v' := by
      intro a ha v hav
      obtain ⟨x, y, rfl, hx⟩ := hv a ((hmem a).1 ha)
      obtain ⟨w, hw, hk, w', rw', -⟩ := hΓ x y _ hx
      rw [fevalA, hw] at hav
      cases hav
      exact ⟨w', lk_vh hk rw'⟩
    have hok2 : ∀ a ∈ es2, ∃ v, fevalA A noGraph O Ps fuel env a = .Ok v := by
      intro a ha
      obtain ⟨x, y, rfl, hx⟩ := hv a ((hmem a).1 ha)
      obtain ⟨w, hw, -⟩ := hΓ x y _ hx
      exact ⟨w, by rw [fevalA]; exact hw⟩
    obtain ⟨vs, hvs⟩ := list_all_ok hok2
    have := set_stuck_list (fun xs0 v hx0 hv => so_insert hO (hDom hok) hx0 hv) hs2 hD hst
    rw [hvs] at this
    cases this
  case setLet t b' es es' e ef xs ks k0 hok hs hef hx hl hlk hfr ha hb ihe iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hst
    have hsl := set_stuck_list (D := fun v => ∃ v', VH S.kinds Cd S.ctors C e v v')
      (fun xs0 v hx0 hv => so_insert hO (hDom hok) hx0 hv) hs
      (fun x hx v hxv => by
        obtain ⟨hkx, xv', rx, -⟩ := (both n (hef x hx)).1 Bf env env' hΓ hTy fuel hfn v hxv
        exact ⟨_, lk_vh hkx rx⟩) hst
    cases env' with
    | Env tys' l' =>
    obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
    have hne : es' ≠ [] := by
      intro h0
      subst h0
      have := tuple_stuck.mp (peelK_stuck (hm m (Int.le_refl _)))
      simp [feval_listA] at this
    have hpl : peel (lets xs es' b') = lets xs es' b' := by
      obtain ⟨e0, es0, he0⟩ := List.exists_cons_of_ne_nil hne
      obtain ⟨x0, xs0, hx0⟩ := List.exists_cons_of_ne_nil (show xs ≠ [] by
        intro h; simp [h, he0] at hl)
      rw [hx0, he0]; simp only [lets, peel]
    exact ⟨m, fun f hf => by
      simp only [peelK]; rw [hpl]
      exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
  case eqSetM a a' b b' e hok ha hb iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, N1, -, e1⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      split at hs
      · next vb hvb =>
        exfalso
        obtain ⟨hkb, vb', rb, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn vb hvb
        obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hka)
        obtain ⟨B1, ys, rfl⟩ := has_setV (.inr hkb)
        cases va' <;> simp only [VK] at ra
        cases vb' <;> simp only [VK] at rb
        cases hka with
        | mset hxa =>
        cases hkb with
        | mset hxb =>
        have da := pm_dom (pm_vh hxa ra)
        have db := pm_dom (pm_vh hxb rb)
        obtain ⟨b1, hb1⟩ := so_subset hO (fuel := fuel) (hDom hok) db da
        obtain ⟨b2, hb2⟩ := so_subset hO (fuel := fuel) (hDom hok) da db
        split at hs
        · cases hs
        · next hop =>
          rw [hO.value_eq] at hop
          by_cases hb : b1 = true <;> simp [hb1, hb2, hb] at hop
        · cases hs
      · next hsb =>
        obtain ⟨m, hm⟩ := ihb Bf env env' hΓ hTy fuel hfn hsb
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case addEmpty a a' T T' e hok hT ha iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_setA, feval_listA, set_insert_all] at hs
    split at hs
    · next va hva =>
      obtain ⟨hka, va', ra, -, -, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
      obtain ⟨ys, hy, -⟩ := so_insert hO (fuel := fuel) (hDom hok) (xs := []) (by simp)
        ⟨_, lk_vh hka ra⟩
      simp [set_elems, hy] at hs
    · next hsa =>
      obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setAdd t t' a a' e hok ht ha iht iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sv hsv =>
      replace hsv := setA_ok hsv
      obtain ⟨hkt, tv', rt, N1, -, e1⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hsv
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inl hkt)
      cases tv' <;> simp only [VK] at rt
      split at hs
      · next va hva =>
        obtain ⟨hka, va', ra, -, -, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
        obtain ⟨ys, hy, -⟩ := so_insert hO (fuel := fuel) (hDom hok) (pw_dom (set_vh hkt rt))
          ⟨_, lk_vh hka ra⟩
        simp [set_elems, hy] at hs
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inl ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case setAddM t t' a a' e hok ht ha iht iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next sv hsv =>
      replace hsv := setA_ok hsv
      obtain ⟨hkt, tv', rt, N1, -, e1⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hsv
      obtain ⟨A1, xs, rfl⟩ := has_setV (.inr hkt)
      cases tv' <;> simp only [VK] at rt
      cases hkt with
      | mset hxt =>
      split at hs
      · next va hva =>
        obtain ⟨hka, va', ra, -, -, -⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn va hva
        obtain ⟨ys, hy, -⟩ := so_insert hO (fuel := fuel) (hDom hok) (pm_dom (pm_vh hxt rt))
          ⟨_, lk_vh hka ra⟩
        simp [set_elems, hy] at hs
      · next hsa =>
        obtain ⟨m, hm⟩ := iha Bf env env' hΓ hTy fuel hfn hsa
        exact ⟨max (max fuel N1) m, fun f hf => by
          simp only [peelK, peel, fevalA, feval_setA, e1 f (by omega), peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m, hm⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inr ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m, fun f hf => by simp only [peelK, peel, fevalA, feval_setA, peelK_stuck (hm f hf)]⟩
    · cases hs
  case finiteSet es es' T T' e hok hT h ih =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hks, t', rt, -, -, -⟩ :=
        (both n h).1 Bf env env' hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      obtain ⟨zs, hz⟩ := so_insert_all hO (fuel := fuel) (hDom hok) (xs := []) (by simp)
        (pw_dom (ves_of_vks hks hvks))
      simp [hz] at hs
    · next hsl =>
      obtain ⟨m, hm⟩ := ih Bf env env' hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK, peel, fevalA, tuple_stuck.mp (peelK_stuck (hm f hf))]⟩
    · cases hs
  case mapApply m m' x x' kk w hok hm hx ihm ihx =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next mv hmv =>
      obtain ⟨hkm, mv', rm, N1, -, e1⟩ := (both n hm).1 Bf env env' hΓ hTy fuel hfn _ hmv
      split at hs
      · next xv hxv =>
        obtain ⟨hkx, xv', rx, -, -, -⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn xv hxv
        obtain ⟨A0, B0, xs, d0, rfl⟩ : ∃ A0 B0 xs d0, mv = .MapV A0 B0 xs d0 := by
          cases hkm; exact ⟨_, _, _, _, rfl⟩
        cases hkm with
        | map hmk hmw hmd =>
        cases mv' <;> try (simp only [VK] at rm; done)
        replace rm := (vk_map_iff.mp rm).1
        obtain ⟨r, hr⟩ := so_map_get hO (fuel := fuel) (hDom hok) (d := d0) ⟨_, lk_vh hkx rx⟩
          (pwe_dom (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm.1))
        simp [hr] at hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := ihx Bf env env' hΓ hTy fuel hfn hst
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := ihm Bf env env' hΓ hTy fuel hfn hst
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case mapUpdated m m' x x' y y' kk w hok hm hx hy ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA] at hs
    split at hs
    · next mv hmv =>
      obtain ⟨hkm, mv', rm, N1, -, e1⟩ := (both n hm).1 Bf env env' hΓ hTy fuel hfn _ hmv
      split at hs
      · next xv hxv =>
        obtain ⟨hkx, xv', rx, N2, -, e2⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn xv hxv
        split at hs
        · next yv hyv =>
          cases hkm with
          | map hmk hmw hmd =>
          cases mv' <;> try (simp only [VK] at rm; done)
          replace rm := (vk_map_iff.mp rm).1
          obtain ⟨zs, hz, -⟩ := so_map_put (fuel := fuel) (hDom hok) (v := yv) ⟨_, lk_vh hkx rx⟩
            (pwe_dom (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm.1))
          simp [hz] at hs
        · next hst =>
          obtain ⟨m0, hm0⟩ := ihy Bf env env' hΓ hTy fuel hfn hst
          exact ⟨max (max (max fuel N1) N2) m0, fun f hf => by
            simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega),
              peelK_stuck (hm0 f (by omega))]⟩
        · cases hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := ihx Bf env env' hΓ hTy fuel hfn hst
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := ihm Bf env env' hΓ hTy fuel hfn hst
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case mapMerge t t' a a' b b' kk w g tps hg hkk hwk ht ha hb iht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hok := EK.ok_of_key (E := S.eqSorts) hkk
    simp only [fevalA] at hs
    split at hs
    · next ks hks =>
      replace hks := setA_ok hks
      obtain ⟨hkt, tv', rt, N1, -, e1⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hks
      split at hs
      · next m1 hm1 =>
        obtain ⟨hk1, m1', r1, N2, -, e2⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hm1
        split at hs
        · next m2 hm2 =>
          exfalso
          obtain ⟨hk2, m2', r2, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hm2
          obtain ⟨A0, xs0, rfl⟩ := has_setV (.inl hkt)
          cases tv' <;> simp only [VK] at rt
          obtain ⟨A1, B1, xs1, d1, rfl⟩ : ∃ A1 B1 xs1 d1, m1 = .MapV A1 B1 xs1 d1 := by
            cases hk1; exact ⟨_, _, _, _, rfl⟩
          cases hk1 with
          | map h1k h1w h1d =>
          cases hk2 with
          | map h2k h2w h2d =>
          cases m1' <;> try (simp only [VK] at r1; done)
          replace r1 := (vk_map_iff.mp r1).1
          cases m2' <;> try (simp only [VK] at r2; done)
          replace r2 := (vk_map_iff.mp r2).1
          have hD := fun {a b : Value} => hDom (fuel := fuel) (a := a) (b := b) hok
          have dks := pw_dom (set_vh hkt rt)
          obtain ⟨rest, hrest, drest⟩ := so_map_without hO hD dks
            (pwe_dom (pwe_vh (fun a b hm => ⟨h2k a b hm, h2w a b hm⟩) r2.1))
          obtain ⟨zs, hzs⟩ := so_map_take hO hD (d := d1)
            (pwe_dom (pwe_vh (fun a b hm => ⟨h1k a b hm, h1w a b hm⟩) r1.1)) dks drest
          simp [set_elems, hrest, hzs] at hs
        · next hst =>
          obtain ⟨m0, hm0⟩ := ihb Bf env env' hΓ hTy fuel hfn hst
          obtain ⟨A0, xs0, rfl⟩ := has_setV (.inl hkt)
          cases tv' <;> simp only [VK] at rt
          exact ⟨max (max (max fuel N1) N2) m0, fun f hf => by
            simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega), e2 f (by omega),
              peelK_stuck (hm0 f (by omega))]⟩
        · cases hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := iha Bf env env' hΓ hTy fuel hfn hst
        obtain ⟨A0, xs0, rfl⟩ := has_setV (.inl hkt)
        cases tv' <;> simp only [VK] at rt
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega),
            peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inl ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m0, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case mapApplyM m m' x x' kk w hok hm hx ihm ihx =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hDk : ∀ {a b : Value}, Has S.kinds Cd kk.lk a → Has S.kinds Cd kk.lk b →
        ∃ r, O.value_eq Ps fuel a b = .Ok r :=
      fun ha hb => ⟨_, open Classical in ek_veq_canonD hO hC.eqKinds hC.eqSrc hok ha hb⟩
    simp only [fevalA] at hs
    split at hs
    · next mv hmv =>
      obtain ⟨hkm, mv', rm, N1, -, e1⟩ := (both n hm).1 Bf env env' hΓ hTy fuel hfn _ hmv
      split at hs
      · next xv hxv =>
        obtain ⟨hkx, -, -, -, -, -⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn xv hxv
        cases hkm with
        | mmap hmk hmw hmd =>
        obtain ⟨r, hr⟩ := so_map_get hO hDk hkx hmk
        simp only at hs
        rw [hr] at hs; cases hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := ihx Bf env env' hΓ hTy fuel hfn hst
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := ihm Bf env env' hΓ hTy fuel hfn hst
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case mapUpdatedM m m' x x' y y' kk w hok hm hx hy ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hDk : ∀ {a b : Value}, Has S.kinds Cd kk.lk a → Has S.kinds Cd kk.lk b →
        ∃ r, O.value_eq Ps fuel a b = .Ok r :=
      fun ha hb => ⟨_, open Classical in ek_veq_canonD hO hC.eqKinds hC.eqSrc hok ha hb⟩
    simp only [fevalA] at hs
    split at hs
    · next mv hmv =>
      obtain ⟨hkm, mv', rm, N1, -, e1⟩ := (both n hm).1 Bf env env' hΓ hTy fuel hfn _ hmv
      split at hs
      · next xv hxv =>
        obtain ⟨hkx, xv', rx, N2, -, e2⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn xv hxv
        split at hs
        · next yv hyv =>
          cases hkm with
          | mmap hmk hmw hmd =>
          obtain ⟨zs, hz, -⟩ := so_map_put (fuel := fuel) hDk (v := yv) hkx hmk
          simp [hz] at hs
        · next hst =>
          obtain ⟨m0, hm0⟩ := ihy Bf env env' hΓ hTy fuel hfn hst
          exact ⟨max (max (max fuel N1) N2) m0, fun f hf => by
            simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega),
              peelK_stuck (hm0 f (by omega))]⟩
        · cases hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := ihx Bf env env' hΓ hTy fuel hfn hst
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := ihm Bf env env' hΓ hTy fuel hfn hst
      exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case mapMergeM t t' a a' b b' kk w g tps hg hkk hwk ht ha hb iht iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hok := EK.ok_of_key (E := S.eqSorts) hkk
    have hDk : ∀ {a b : Value}, Has S.kinds Cd kk.lk a → Has S.kinds Cd kk.lk b →
        ∃ r, O.value_eq Ps fuel a b = .Ok r :=
      fun ha hb => ⟨_, open Classical in ek_veq_canonD hO hC.eqKinds hC.eqSrc hok ha hb⟩
    simp only [fevalA] at hs
    split at hs
    · next ks hks =>
      replace hks := setA_ok hks
      obtain ⟨hkt, tv', rt, N1, -, e1⟩ := (both n ht).1 Bf env env' hΓ hTy fuel hfn _ hks
      split at hs
      · next m1 hm1 =>
        obtain ⟨hk1, m1', r1, N2, -, e2⟩ := (both n ha).1 Bf env env' hΓ hTy fuel hfn _ hm1
        split at hs
        · next m2 hm2 =>
          exfalso
          obtain ⟨hk2, m2', r2, -, -, -⟩ := (both n hb).1 Bf env env' hΓ hTy fuel hfn _ hm2
          obtain ⟨A0, xs0, rfl⟩ := has_setV (.inl hkt)
          cases hk1 with
          | mmap h1k h1w h1d =>
          cases hk2 with
          | mmap h2k h2w h2d =>
          have dks : ∀ k ∈ xs0, Has S.kinds Cd kk.lk k := (has_set_inv hkt).1
          obtain ⟨rest, hrest, drest⟩ := so_map_without hO hDk dks h2k
          obtain ⟨zs, hzs⟩ := so_map_take hO hDk h1k dks drest
          simp only [set_elems, hrest] at hs
          rw [hzs] at hs; cases hs
        · next hst =>
          obtain ⟨m0, hm0⟩ := ihb Bf env env' hΓ hTy fuel hfn hst
          obtain ⟨A0, xs0, rfl⟩ := has_setV (.inl hkt)
          cases tv' <;> simp only [VK] at rt
          exact ⟨max (max (max fuel N1) N2) m0, fun f hf => by
            simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega), e2 f (by omega),
              peelK_stuck (hm0 f (by omega))]⟩
        · cases hs
      · next hst =>
        obtain ⟨m0, hm0⟩ := iha Bf env env' hΓ hTy fuel hfn hst
        obtain ⟨A0, xs0, rfl⟩ := has_setV (.inl hkt)
        cases tv' <;> simp only [VK] at rt
        exact ⟨max (max fuel N1) m0, fun f hf => by
          simp only [peelK, peel, fevalA, feval_listA, e1 f (by omega),
            peelK_stuck (hm0 f (by omega))]⟩
      · cases hs
    · next hst =>
      obtain ⟨m0, hm0⟩ := iht Bf env env' hΓ hTy fuel hfn (setA_stuck hst (fun w hw =>
        has_setV (.inl ((both n ht).1 Bf env env' hΓ hTy fuel hfn w hw).1)))
      exact ⟨m0, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case constMap d d' K V kk w g tps hg hK hV hd ihd =>
    intro Bf env env' hΓ hTy fuel hfn hs
    simp only [fevalA, feval_map_entriesA] at hs
    split at hs
    · cases hs
    · next hsd =>
      obtain ⟨m0, hm0⟩ := ihd Bf env env' hΓ hTy fuel hfn hsd
      exact ⟨m0, fun f hf => by
        simp only [peelK, peel, fevalA, feval_listA, peelK_stuck (hm0 f hf)]⟩
    · cases hs
  case finiteMapCons ps d x y m' x' y' K V kk w hok hm hx hy hdt ihm ihx ihy =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hdv : ∃ dv, fevalA A noGraph O Ps fuel env d = .Ok dv := by
      rcases hdt (by simpa [LSig.at] using hSP) with ht | ⟨c, tps, rfl, hc, hni⟩
      · obtain ⟨dv, h, -⟩ := total_ok (A := A) (G := noGraph) (O := O) (P := Ps) (envOk_all hΓ).has ht fuel
        exact ⟨dv, h⟩
      · obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.mp hc
        obtain ⟨fs, hcf⟩ := hC.noInv hSP c c' hc' hni
        exact ⟨.ADTV c (erase_all (O.resolve_all (env_types env) tps)) [], by simp only [fevalA, feval_listA, construct_of hcf (Am := A)]⟩
    obtain ⟨dv, hdv⟩ := hdv
    simp only [fevalA] at hs
    split at hs
    · split at hs
      · cases hs
      · next hds => rw [hdv] at hds; cases hds
      · cases hs
    · next hst =>
      rcases map_entries_append_stuck hst with hps | ⟨xs, hxs, hrest⟩
      · have hmS : fevalA A noGraph O Ps fuel env (.FiniteMap ps d K V) = .Stuck := by
          simp only [fevalA, hps]
        obtain ⟨m0, hm0⟩ := ihm Bf env env' hΓ hTy fuel hfn hmS
        exact ⟨m0, fun f hf => by simp only [peelK, peel, fevalA, peelK_stuck (hm0 f hf)]⟩
      · have hmv : fevalA A noGraph O Ps fuel env (.FiniteMap ps d K V) =
            .Ok (.MapV (O.resolve (env_types env) K) (O.resolve (env_types env) V) xs dv) := by
          simp only [fevalA, hxs, hdv]
        obtain ⟨hkm, mv', rm, N1, -, e1⟩ := (both n hm).1 Bf env env' hΓ hTy fuel hfn _ hmv
        rcases hrest with hxs' | ⟨xv, hxv, hrest⟩
        · obtain ⟨m0, hm0⟩ := ihx Bf env env' hΓ hTy fuel hfn hxs'
          exact ⟨max (max fuel N1) m0, fun f hf => by
            simp only [peelK, peel, fevalA, e1 f (by omega), peelK_stuck (hm0 f (by omega))]⟩
        · obtain ⟨hkx, xv', rx, N2, -, e2⟩ := (both n hx).1 Bf env env' hΓ hTy fuel hfn xv hxv
          rcases hrest with hys' | ⟨yv, hyv, hput⟩
          · obtain ⟨m0, hm0⟩ := ihy Bf env env' hΓ hTy fuel hfn hys'
            exact ⟨max (max (max fuel N1) N2) m0, fun f hf => by
              simp only [peelK, peel, fevalA, e1 f (by omega), e2 f (by omega),
                peelK_stuck (hm0 f (by omega))]⟩
          · exfalso
            cases hkm with
            | map hmk hmw hmd =>
            cases mv' <;> try (simp only [VK] at rm; done)
            replace rm := (vk_map_iff.mp rm).1
            obtain ⟨zs, hz, -⟩ := so_map_put (fuel := fuel) (hDom hok) (v := yv) ⟨_, lk_vh hkx rx⟩
              (pwe_dom (pwe_vh (fun a b hm => ⟨hmk a b hm, hmw a b hm⟩) rm.1))
            rw [hz] at hput
            cases hput
    · cases hs
  case finiteMapLet ps d b' K V kk kf ws z es' ks k0 hok hkf hx hl hlk hw hfr ha hb ihk iha ihb =>
    intro Bf env env' hΓ hTy fuel hfn hs
    have hsl := map_stuck_list (D := fun v => ∃ v', VH S.kinds Cd S.ctors C kk v v')
      (fun acc kv vv hacc hkv => so_map_put (hDom hok) hkv hacc)
      (fun x y hm v hxv => by
        obtain ⟨hkx, xv', rx, -⟩ := (both n (hkf x y hm)).1 Bf env env' hΓ hTy fuel hfn v hxv
        exact ⟨_, lk_vh hkx rx⟩) hs
    cases env' with
    | Env tys' l' =>
    obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
    have hpl : peel (lets (ws ++ [z]) es' b') = lets (ws ++ [z]) es' b' := by
      obtain ⟨x0, xs0, hx0⟩ := List.exists_cons_of_ne_nil (by simp : ws ++ [z] ≠ [])
      obtain ⟨e0, es0, he0⟩ := List.exists_cons_of_ne_nil (show es' ≠ [] by
        intro h; simp [h] at hl)
      rw [hx0, he0]; simp only [lets, peel]
    exact ⟨m, fun f hf => by
      simp only [peelK]; rw [hpl]
      exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
  case adtInvLet c c' p fields B I J n0 ks k0 tps tps' es es' xs hc hv0 hx hl hlk hfr hI hi ha hk0
      hp ihi iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨fns, cs, ss, is, eqm, ft, c0, s, s0, tpsS, eq, inv, tparams, hPs, hcs, hss, hfun⟩ :=
      hC.inv c p fields B hv0
    cases env' with
    | Env tys' l' =>
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      obtain ⟨hks, t', rt, Ne2, -, e2⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvks⟩ := vk_tuple_inv rt
      have hln := vks_length hvks
      have hvx : feval_listA A noGraph O Ps fuel (.Env (env_types env) (letEnv xs vs []))
          (xs.map .Variable) = .Ok vs := vars_eval (letEnv_lookups hx (by omega))
      have hE := envOk_vars (G := G) (O := O) (P := P) (l := []) (l' := l') (tys := env_types env)
        (tys' := tys') (B := Bf) hx hlk hks hvks
      have hTx : TyOk O Θ (.Env (env_types env) (letEnv xs vs [])) :=
        tyOk_types hTy rfl
      have hlow : ∀ f', max fuel Ne2 ≤ f' → feval G O P f' (.Env tys' l')
          (lets xs es' (.Assume J (.ADT c' tps' (xs.map .Variable)))) =
          feval G O P f' (.Env tys' (letEnv xs vs' l')) (.Assume J (.ADT c' tps' (xs.map .Variable))) :=
        fun f' hf' => lets_ok hfr hl (eval_tuple_inv (e2 f' (by omega)))
      subst hPs
      rw [fconstructA] at hs
      simp only [hcs, hss] at hs
      have hI0 := fun (r : Result Value) (hB : fevalA A noGraph O
          (.Program fns cs ss is eqm ft) fuel (Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)]) B = r) =>
        (instInv_eval (f1 := fuel) (tps := erase_all (O.resolve_all (env_types env) tps))
          (env1 := Env.Env (bind_types tparams tps (env_types env))
            [.Binding p (.ADTV c (erase_all (O.resolve_all (env_types env) tps)) vs)])
          (by simp [env_vars, lookup_var]) ⟨fns, cs, ss, is, eqm, ft, c0, rfl, hcs⟩ hvx rfl n0 B I
            hI).symm.trans hB
      split at hs
      · next holds hcall =>
        obtain ⟨_, bs, hbs, hB⟩ := fcall_inv rfl hfun hcall
        simp only [bind_all, Result.Ok.injEq] at hbs
        subst hbs
        replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).ok hB)
        obtain ⟨hkI, w', r1, Ne1, -, e1⟩ := (both n hi).1 Bf _ _ hE hTx fuel hfn _ hB
        rw [vr_prim r1 (by cases hkI; assumption)] at e1
        exact ⟨max (max fuel Ne1) Ne2, fun f hf => by
          simp only [peelK]; rw [peel_lets (by simp only [peel])]
          rw [hlow f (by omega)]
          exact assume_stuck (e1 f (by omega)) (fun b hb => by
            subst hb; cases b
            · rfl
            · simp at hs)⟩
      · next hcall =>
        obtain ⟨_, hb | ⟨bs, hbs, hB⟩⟩ := fcall_stuck_inv rfl hfun hcall
        · simp [bind_all] at hb
        simp only [bind_all, Result.Ok.injEq] at hbs
        subst hbs
        replace hB := hI0 _ ((Inox.FMono.feval_mono_all hO (by omega : fuel - 1 ≤ fuel) _ _).stuck hB)
        obtain ⟨m, hm⟩ := ihi Bf _ _ hE hTx fuel hfn hB
        exact ⟨max (max fuel m) Ne2, fun f hf => by
          simp only [peelK]; rw [peel_lets (by simp only [peel])]
          rw [hlow f (by omega)]
          simp only [fevalA, feval_boolA, peelK_stuck (hm f (by omega))]⟩
      · cases hs
    · next hsl =>
      obtain ⟨m, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m, fun f hf => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f hf)))⟩
    · cases hs
  case unintRefLet f c g r r' xs ys ks k0 tps' tpc es es' pred p' m hu hg hr ha hy hl hfr hp hug iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnS f c g hu
    cases env' with
    | Env tys' l' =>
    simp only [List.nodup_cons] at hy
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval O Ps fuel f vs = .Stuck := by
        rw [← feval_unint hO hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      have hln := list_length es
      have hlk := letEnv_lookups (l := l') (vs := vs') hy.2 (by omega)
      have ey : feval G O P f' (.Env tys' (letEnv ys vs' l')) (.FunctionInvocation c tpc []) =
          .Ok wc := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      simp only [peelK]; rw [peel_lets (by simp only [peel])]
      rw [lets_ok hfr hl es]
      simp only [fevalA, feval_listA, ey,
        vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f') (tys := tys') hlk]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      simp only [hggs]
    · next hsl =>
      obtain ⟨m0, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m0, fun f' hf' => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f' hf')))⟩
    · cases hs
  case unintRefGuardLet f c g r r' xs ys ks k0 tps' tpc es es' pred p' m ts hu hg hr ha hy hl hfr hp hug iha =>
    intro Bf env env' hΓ hTy fuel hfn hs
    obtain ⟨gc, wc, hgc, hgcv, -, hUS⟩ := hUnS f c g hu
    cases env' with
    | Env tys' l' =>
    simp only [List.nodup_cons] at hy
    have hsC := (Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) _ env).stuck hs
    simp only [fevalA] at hs
    split at hs
    · next vs hvs =>
      have hvsC := (Inox.FMono.le_eval_list (A' := asmC noGraph O Ps) (fun a _ =>
        Inox.FMono.feval_mono_allA hO hAle (Int.le_refl fuel) a env)).ok hvs
      have hu' : unintEval O Ps fuel f vs = .Stuck := by
        rw [← feval_unint hO hvsC]; exact hsC
      have hUS' := hUS fuel vs hu'
      obtain ⟨hHas, t', rt, Ne1, -, e1⟩ :=
        (both n ha).1 Bf env _ hΓ hTy fuel hfn (.TupleV vs) (by simp only [fevalA, hvs])
      obtain ⟨vs', rfl, hvrs⟩ := vk_tuple_inv rt
      obtain ⟨gg, hgg, hggs⟩ := hUS' ks k0 vs' hg hHas hvrs
      refine ⟨max (max fuel Ne1) 1, fun f' hf' => ?_⟩
      have es := eval_tuple_inv (e1 f' (by omega))
      have hln := list_length es
      have hlk := letEnv_lookups (l := l') (vs := vs') hy.2 (by omega)
      have ey : feval G O P f' (.Env tys' (letEnv ys vs' l')) (.FunctionInvocation c tpc []) =
          .Ok wc := by
        simp only [fevalA, feval_listA]
        rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgc]
        exact hgcv
      simp only [peelK]; rw [peel_lets (by simp only [peel])]
      rw [lets_ok hfr hl es]
      simp only [fevalA, feval_listA, ey,
        vars_eval (A := asmC G O P) (G := G) (O := O) (P := P) (n := f') (tys := tys') hlk]
      rw [fcallA, dite_eq_right_of_eq_false (eq_false (by omega)), hgg]
      simp only [hggs]
    · next hsl =>
      obtain ⟨m0, hm⟩ := iha Bf env _ hΓ hTy fuel hfn (tuple_stuck.mpr hsl)
      exact ⟨m0, fun f' hf' => by
        simp only [peelK]; rw [peel_lets (by simp only [peel])]
        exact lets_stuck hfr hl (tuple_stuck.mp (peelK_stuck (hm f' hf')))⟩
    · cases hs

end Evaluation

end Inox.Lowered
