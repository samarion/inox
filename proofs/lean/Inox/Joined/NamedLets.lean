/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.NamedLams
public import Inox.NameLets
public import Inox.Joined.ExtEval
import all Inox.FEval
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
# Inputs whose lets are variables

The input `R.nameLet d` has the variable of a let of the constraints of `R` as a variable of its own, a
constraint that it equals the expression that the let binds to it, and the bodies of such lets in their
places. The program may not compare function values: where the variable holds one, no constraint says what it
is, but the link does (`Link.lets`, `fnLets`). Every solution of `R` extends to one of it (`inputSolution_nameLet`), so that `R` has no solution
where it has none (`no_solution_nameLets`). So a lambda that captures the variable of a let captures a
variable of the input, as the lambda of the query captures a constant that the solver defines.
-/

namespace Inox.Joined

open Inox.Semantics Inox.Bridge Inox.TypedTerms Inox.FMono

/-- The variable `x` that lets bind to the expression `e`, of the type `T`, whose values are or hold function values
if `fn`. -/
structure NamedLet where
  x : Id
  e : Expr
  T : Ty
  fn : Bool := false

/-- The variable in the place of the lets. -/
def NamedLet.naming (d : NamedLet) : Naming := { x := d.x, lam := d.e, out := true }

/-- The input with the variable of `d`, which equals its expression unless they are or hold function values, in the place of its lets in the
constraints, after their simplifications. -/
def InputRead.nameLet (R : InputRead) (d : NamedLet) : InputRead :=
  { R.addVars [d.x] [d.T] with
    query := (R.query.map fun q => d.naming.lets (R.steppedOf q)) ++
      if d.fn then [] else [.Equals (.Variable d.x) d.e] }

/-- `nameLet` of each of `ds`, one after the other. -/
def InputRead.nameLets (R : InputRead) (ds : List NamedLet) : InputRead := ds.foldl InputRead.nameLet R

/-- The variables of `ds` whose values are or hold function values, with their expressions. -/
def fnLets (ds : List NamedLet) : List (Id × Expr) := (ds.filter (·.fn)).map fun d => (d.x, d.e)

theorem fnLets_cons (d : NamedLet) (ds : List NamedLet) : fnLets (d :: ds) = fnLets [d] ++ fnLets ds := by
  simp only [fnLets, ← List.map_append, ← List.filter_append, List.singleton_append]

/-- The values of `e` are of the type `T` for the semantics, as `L` finds of the expressions that conditionals choose
from and that tuples, constructions without an invariant, and the literals, updates and merges of maps are made of,
and of the function values that are applied to such, and the tuples, maps and datatypes that components are of, which are
of the types that `I` gives, up to the depth `n`. -/
def builtTy (L : Expr → Ty → Bool) (I : Expr → Option Ty) (cs : List Constructor) (ss : List ADTSort) : Nat → Expr → Ty → Bool
  | 0, e, T => L e T
  | n + 1, e, T => L e T || match e, T with
    | .IfExpr _ a b, T => builtTy L I cs ss n a T && builtTy L I cs ss n b T
    | .Tuple es, .TupleType Ts => es.length == Ts.length && (es.zip Ts).all fun p => builtTy L I cs ss n p.1 p.2
    | .ADT c tps es, .ADTType s Us => Inox.Closures.noInvCtor cs ss c && ebeqs tps Us && Us.all (closedIn 1000 []) &&
      match lookup_ctor cs c, lookup_sort ss s with
      | .Ok (.Constructor _ s' fs), .Ok (.Sort _ xs _ _) => s' == s && es.length == fs.length &&
        (es.zip fs).all fun
          | (e, .Param _ F) => closedIn 1000 [] F &&
            builtTy L I cs ss n e (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types xs Us [])) F)
      | _, _ => false
    | .FiniteMap ps d K V, .MapType K' V' => ebeq K K' && ebeq V V' && builtTy L I cs ss n d V &&
      ps.all fun | .ExprPair k v => builtTy L I cs ss n k K && builtTy L I cs ss n v V
    | .MapUpdated m k v, .MapType K V => builtTy L I cs ss n m (.MapType K V) && builtTy L I cs ss n k K &&
      builtTy L I cs ss n v V
    | .MapMerge a m m', .MapType K V => builtTy L I cs ss n a (.SetType K) && builtTy L I cs ss n m (.MapType K V) &&
      builtTy L I cs ss n m' (.MapType K V)
    | .Application f es, T => match I f with
      | some (.FunctionType Ts U) => ebeq U T && es.length == Ts.length && builtTy L I cs ss n f (.FunctionType Ts U) &&
        (es.zip Ts).all fun p => builtTy L I cs ss n p.1 p.2
      | _ => false
    | .TupleSelect a i, T => match I a with
      | some (.TupleType Ts) => decide (1 ≤ i) && Ts[(i - 1).toNat]?.any (ebeq · T) && builtTy L I cs ss n a (.TupleType Ts)
      | _ => false
    | .MapApply a _, T => match I a with
      | some (.MapType K V) => ebeq V T && builtTy L I cs ss n a (.MapType K V)
      | _ => false
    | .ADTSelector a f, T => match I a with
      | some (.ADTType s As) => (semFieldTy cs ss s As f).any (ebeq · T) && sameClosed [] T T &&
        builtTy L I cs ss n a (.ADTType s As)
      | _ => false
    | _, _ => false

section
variable {O : Oracle} {P : Program} {G : Graph} {A : Asm} {m : Int} {env : Env}

/-- What evaluation keeps of the values of a list of expressions. -/
theorem listA_forall₂ : ∀ {es : List Expr} {vs : List Value}, feval_listA A G O P m env es = .Ok vs →
    List.Forall₂ (fun e v => fevalA A G O P m env e = .Ok v) es vs
  | [], vs, h => by rw [feval_listA] at h; cases h; exact .nil
  | e :: es, vs, h => by
    rw [feval_listA] at h
    split at h
    · next v hv =>
      split at h
      · next ws hws => cases h; exact .cons hv (listA_forall₂ hws)
      · cases h
      · cases h
    · cases h
    · cases h

/-- The entries of the literal of a map have the property that its keys and values have, and its keys are distinct. -/
theorem map_entriesA_all (hO : O.Sound) {p q : Value → Prop} : ∀ {ps : List ExprPair} {acc xs : List MapEntry},
    feval_map_entriesA A G O P m env acc ps = .Ok xs →
      (∀ k v, ExprPair.ExprPair k v ∈ ps → (∀ w, fevalA A G O P m env k = .Ok w → p w) ∧
        ∀ w, fevalA A G O P m env v = .Ok w → q w) →
      (∀ k w, MapEntry.MapEntry k w ∈ acc → p k ∧ q w) → Inox.Lowered.Dist O P (map_keys acc) →
        (∀ k w, MapEntry.MapEntry k w ∈ xs → p k ∧ q w) ∧ Inox.Lowered.Dist O P (map_keys xs)
  | [], acc, xs, h, _, ha, hd => by rw [feval_map_entriesA] at h; cases h; exact ⟨ha, hd⟩
  | .ExprPair k v :: ps, acc, xs, h, hp, ha, hd => by
    rw [feval_map_entriesA] at h
    split at h
    · next kv hk =>
      split at h
      · next vv hv =>
        split at h
        · next acc2 h2 =>
          obtain ⟨h1, h3⟩ := hp k v (.head _)
          exact map_entriesA_all hO h (fun k v hm => hp k v (.tail _ hm))
            (all_map_put_kv (p := fun k w => p k ∧ q w) h2 ha ⟨h1 _ hk, h3 _ hv⟩) (Inox.Lowered.dist_map_put hO hd h2)
        · cases h
        · cases h
      · cases h
      · cases h
    · cases h
    · cases h

/-- The arguments of a constructor whose fields are of closed types are of these types. -/
theorem paramsTyped_of (hTW : O.TypingWF P) {xs : List Id} {Us : List Ty} (hU : ∀ U ∈ Us, closedIn 1000 [] U = true)
    {Q : Expr → Value → Prop} {E : List Binding} : ∀ {es : List Expr} {fs : List Param} {vs : List Value} {w : List Binding},
    es.length = fs.length → List.Forall₂ Q es vs →
      (∀ e x F v, (e, Param.Param x F) ∈ es.zip fs → Q e v → closedIn 1000 [] F = true ∧ O.has_type P (.Env [] E) v
        (Inox.TypeSubst.dsubst (Inox.TypeSubst.bindS Inox.TypeSubst.noS (bind_types xs Us [])) F) = true) →
      Inox.Lowered.ParamsTyped O P (.Env (bind_types xs Us []) w) vs fs
  | [], [], vs, w, _, h, _ => by cases h; trivial
  | [], _ :: _, _, _, h, _, _ | _ :: _, [], _, _, h, _, _ => by simp at h
  | e :: es, .Param x F :: fs, vs, w, hl, h, ht => by
    cases h with
    | cons he h =>
    obtain ⟨hF, h1⟩ := ht e x F _ (.head _) he
    refine ⟨?_, paramsTyped_of hTW hU (by simpa using hl) h fun e x F v hm => ht e x F v (.tail _ hm)⟩
    rw [← h1]
    exact Inox.TypeSubst.has_type_dsubst_closed hTW.toAnswered (Inox.TypeSubst.erc_bind_types Inox.TypeSubst.erc_nil xs Us
      fun U hm => pair_closedIn (hU U hm)) w E _ F (pair_closedIn hF)

/-- The values of the expressions of `builtTy` are of the type, if those of `L` are. -/
theorem builtTy_sound (hO : O.Sound) (hRsp : O.Respects) (hTW : O.TypingWF P) (hft : TotalFns P) {bs : List Binding}
    {L : Expr → Ty → Bool} {I : Expr → Option Ty}
    (hL : ∀ (E : List Binding) e T v, L e T = true → feval noGraph O P m (.Env [] bs) e = .Ok v →
      O.has_type P (.Env [] E) v T = true) :
    ∀ (n : Nat) (E : List Binding) (e : Expr) (T : Ty) (v : Value), builtTy L I (pCs P) (pSs P) n e T = true →
      feval noGraph O P m (.Env [] bs) e = .Ok v → O.has_type P (.Env [] E) v T = true
  | 0, E, e, T, v, h, hv => hL E e T v h hv
  | n + 1, E, e, T, v, h, hv => by
    have ihE := builtTy_sound hO hRsp hTW hft (I := I) hL n
    have ih := ihE E
    have hA := hTW.toAnswered
    unfold builtTy at h
    rcases (Bool.or_eq_true ..).mp h with h | h
    · exact hL E e T v h hv
    split at h
    · next c a b T _ =>
      simp only [Bool.and_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · split at hv
        · exact ih _ _ _ h.1 hv
        · exact ih _ _ _ h.2 hv
      · cases hv
      · cases hv
    · next es Ts _ =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        cases hv
        refine (Inox.Lowered.has_type_tuple hO hA).mpr ⟨vs, rfl, ?_⟩
        have hf := listA_forall₂ hvs
        refine List.forall₂_iff_zip.mpr ⟨hf.length_eq.symm.trans h.1, fun {v T} hm => ?_⟩
        obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
        simp only [List.length_zip] at hi
        have hi' : i < es.length := by have := hf.length_eq; omega
        simp only [List.getElem_zip, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact ih _ _ _ (h.2 (es[i], Ts[i]) (List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega,
          by simp only [List.getElem_zip]⟩)) (hf.get hi' (by omega))
      · cases hv
      · cases hv
    · next c tps es s Us _ =>
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨hinv, htp⟩, hU⟩, h⟩ := h
      obtain rfl := ebeqs_sound htp
      split at h
      swap
      · cases h
      next c0 s' fs s0 xs inv eq hc hs =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨rfl, hl⟩, hfs⟩ := h
      rw [fevalA] at hv
      split at hv
      · next vs hvs =>
        obtain ⟨fns, cs, ss, is, eqs, ft⟩ := P
        rw [Inox.Closures.construct_noinv' hO (show Program.Program fns cs ss is eqs ft = _ from rfl) hinv] at hv
        cases hv
        have hi : inv = none := by
          simp only [Inox.Closures.noInvCtor, pCs, pSs] at hinv hc hs
          rw [hc] at hinv
          dsimp only at hinv
          rw [hs] at hinv
          cases inv with
          | none => rfl
          | some _ => simp at hinv
        subst hi
        refine (Inox.Lowered.has_type_adt hO hA).mpr ⟨c, _, vs, c0, fs, s0, xs, none, eq, rfl, hc, hs, rfl,
          paramsTyped_of (E := E) hTW hU hl (listA_forall₂ hvs) (fun e x F v hm he => ?_), fun f hf => by cases hf⟩
        have := hfs _ hm
        simp only [Bool.and_eq_true] at this
        exact ⟨this.1, ih _ _ _ this.2 he⟩
      · cases hv
      · cases hv
    · next ps d K V K' V' _ =>
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨⟨⟨hK, hV⟩, hd⟩, hp⟩ := h
      obtain rfl := ebeq_sound hK
      obtain rfl := ebeq_sound hV
      rw [fevalA] at hv
      split at hv
      · next xs hxs =>
        split at hv
        · next d' hd' =>
          cases hv
          obtain ⟨h1, h2⟩ := map_entriesA_all hO (p := fun k => O.has_type P (.Env [] E) k K = true)
            (q := fun w => O.has_type P (.Env [] E) w V = true) hxs (fun k v hm => by
              have := hp _ hm
              simp only [Bool.and_eq_true] at this
              exact ⟨fun w hw => ih _ _ _ this.1 hw, fun w hw => ih _ _ _ this.2 hw⟩)
            (fun _ _ hm => by cases hm) Inox.Lowered.dist_nil
          exact (Inox.Lowered.has_type_map hO hA).mpr ⟨_, _, xs, d', rfl, rfl, rfl, ih _ _ _ hd hd', h1, h2⟩
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next a k w K V _ =>
      simp only [Bool.and_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · next m1 h1 =>
        obtain ⟨kt, vt, xs, d, rfl, e1, e2, hd, hx, hD⟩ := (Inox.Lowered.has_type_map hO hA).mp (ih _ _ _ h.1.1 h1)
        split at hv
        · next k1 hk =>
          split at hv
          · next w1 hw =>
            dsimp only at hv
            split at hv
            · next ys hys =>
              cases hv
              exact (Inox.Lowered.has_type_map hO hA).mpr ⟨kt, vt, ys, d, rfl, e1, e2, hd,
                all_map_put_kv (p := fun k w => O.has_type P (.Env [] E) k K = true ∧ O.has_type P (.Env [] E) w V = true)
                  hys hx ⟨ih _ _ _ h.1.2 hk, ih _ _ _ h.2 hw⟩, Inox.Lowered.dist_map_put hO hD hys⟩
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next a m1 m2 K V _ =>
      simp only [Bool.and_eq_true] at h
      rw [fevalA] at hv
      split at hv
      · next ks hks =>
        obtain ⟨B, us, rfl, hks'⟩ := Inox.ClosedEval.feval_setA_ok hks
        obtain ⟨_, _, e0, -, hu, -⟩ := (Inox.Lowered.has_type_set hO hA).mp (ih _ _ _ h.1.1 hks')
        cases e0
        split at hv
        · next v1 h1 =>
          obtain ⟨_, _, xs, d1, rfl, -, -, hd1, hx, -⟩ := (Inox.Lowered.has_type_map hO hA).mp (ih _ _ _ h.1.2 h1)
          split at hv
          · next v2 h2 =>
            obtain ⟨kt, vt, ys, d, rfl, e1, e2, hd, hy, hD⟩ := (Inox.Lowered.has_type_map hO hA).mp (ih _ _ _ h.2 h2)
            dsimp only at hv
            split at hv
            · next rest hr =>
              split at hv
              · next zs hz =>
                cases hv
                exact (Inox.Lowered.has_type_map hO hA).mpr ⟨kt, vt, zs, d, rfl, e1, e2, hd,
                  all_map_take hO.toSoundRest hd1 (fun k w hm => (hx k w hm).2) hz hu
                    (all_map_without_kv (p := fun k w => O.has_type P (.Env [] E) k K = true ∧
                      O.has_type P (.Env [] E) w V = true) hr hy),
                  Inox.Lowered.dist_map_take hO
                    (Inox.Lowered.dist_sublist hO (Inox.Lowered.map_without_keys_sublist hr) hD) hz⟩
              · cases hv
              · cases hv
            · cases hv
            · cases hv
          · cases hv
          · cases hv
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next T f es _ =>
      split at h
      swap
      · cases h
      next Ts U _ =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
      obtain ⟨⟨⟨hU, hl⟩, hf⟩, hes⟩ := h
      obtain rfl := ebeq_sound hU
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        split at hv
        · next xs hxs =>
          have hx : O.have_types P (.Env [] E) xs Ts = true := by
            have hf' := listA_forall₂ hxs
            refine (Inox.Lowered.have_types_iff hO hA).mpr (List.forall₂_iff_zip.mpr ⟨hf'.length_eq.symm.trans hl,
              fun {v T} hm => ?_⟩)
            obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hm
            simp only [List.length_zip] at hi
            have hi' : i < es.length := by have := hf'.length_eq; omega
            simp only [List.getElem_zip, Prod.mk.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ih _ _ _ (hes (es[i], Ts[i]) (List.mem_iff_getElem.mpr ⟨i, by simp only [List.length_zip]; omega,
              by simp only [List.getElem_zip]⟩)) (hf'.get hi' (by omega))
          obtain ⟨ps, body, ⟨tys, vars⟩, rfl, -, hfh, hfr, -⟩ := (Inox.Lowered.has_type_fn hO hA).mp (ih _ _ _ hf hw)
          obtain ⟨l, r, hr⟩ := terminates_apply hO hA hft hfr hx
          have ht := Inox.Lowered.function_has_type_apply hO hA hfh hr hx
          have hr' : fapplyA (asmC noGraph O P) noGraph O P l (.ClosureV ps body (.Env tys vars)) xs = .Ok r := by
            rw [apply] at hr
            rw [fapplyA_closure]
            split at hr
            · cases hr
            · next hl0 =>
              rw [dite_eq_right hl0]
              split at hr
              · next bs' hbs' =>
                rw [hbs']
                exact Inox.Complete.feval_of_eval hO hRsp hTW hr
              · cases hr
              · cases hr
          obtain rfl := Inox.FMono.fapply_ok_unique hO hv hr'
          exact ht
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next T a i _ =>
      split at h
      swap
      · cases h
      next Ts _ =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at h
      obtain ⟨⟨hi, U, hU, hUT⟩, ha⟩ := h
      obtain rfl := ebeq_sound hUT
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        obtain ⟨xs, rfl, hx⟩ := (Inox.Lowered.has_type_tuple hO hA).mp (ih _ _ _ ha hw)
        obtain ⟨r, hr, ht⟩ := nth_comp_typed hx hi hU
        rw [show nth xs i = .Ok v from hv] at hr
        cases hr
        exact ht
      · cases hv
      · cases hv
    · next T a b _ =>
      split at h
      swap
      · cases h
      next K V _ =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨hV, ha⟩ := h
      obtain rfl := ebeq_sound hV
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hxs, -⟩ := (Inox.Lowered.has_type_map hO hA).mp (ih _ _ _ ha hw)
        split at hv
        · next k _ =>
          rcases Inox.Bridge.map_get_val hO.toSoundRest (show O.map_get P m xs k d = .Ok v from hv) with rfl | ⟨x, hx⟩
          · exact hd
          · exact (hxs _ _ hx).2
        · cases hv
        · cases hv
      · cases hv
      · cases hv
    · next T a f _ =>
      split at h
      swap
      · cases h
      next s As _ =>
      simp only [Bool.and_eq_true, Option.any_eq_true] at h
      obtain ⟨⟨⟨U, hU, hUT⟩, hc⟩, ha⟩ := h
      obtain rfl := ebeq_sound hUT
      rw [has_type_sameClosed hTW hc E []]
      rw [fevalA] at hv
      split at hv
      · next w hw =>
        refine semFieldTy_sound hO hTW hU (ihE [] _ _ _ ha hw) ?_
        dsimp only [noGraph] at hv
        split at hv
        · next c vtps xs =>
          obtain ⟨_, cs, _, _, _, _⟩ := P
          dsimp only at hv
          split at hv
          · next q hq =>
            obtain ⟨k, s', fs⟩ := q
            exact ⟨_, _, _, _, _, _, rfl, hq, hv⟩
          · cases hv
          · cases hv
        · cases hv
      · cases hv
      · cases hv
    · cases h

end

/-- Where functions are total, the values of `e` are of the type `T`: the type that the variables of `R` give it
(`hasTyE`), a type without function values (`shB`), such as that of a literal, or that of a lambda whose body always has a
value (`namedTyOk`). -/
def letLeaf (R : InputRead) (e : Expr) (T : Ty) : Bool :=
  let : ByResults := ⟨false, [], []⟩
  (hasTyE R.funs R.ctors R.sorts (instL (lamGtU R e)) 1000 [] (sideTys R e) (sideKnown R noCond e)
      (sideCtx R e) e).any (ebeq T) && sameClosed [] T T && sideVars R e &&
    (tcE R.ctors R.sorts (instL (lamGtU R e)) [] (sideCtx R e) e).isSome || shB R.program T && sideTy R noCond e T ||
  match e, T with
  | .Lambda ps b, .FunctionType Ts U => namedTyOk R ⟨"", ps, b, Ts, U⟩
  | _, _ => false

/-- The type of `e`, by those of the variables of `R`. -/
def letTy (R : InputRead) (e : Expr) : Option Ty := (tcE R.ctors R.sorts (R.stepGt e) [] (sideCtx R e) e).map erase

/-- The semantics gives the values of the expression of `d`, which are or hold function values, the type of `d`: where functions are partial, one
whose function values are type-checked closures (`typedPart`), and where they are total, what the parts of the
expression have (`builtTy`) of the types that the variables of `R` give them, or as lambdas whose bodies always have
values (`letLeaf`). -/
def fnLetTyped (R : InputRead) (d : NamedLet) : Bool :=
  if R.total then builtTy (letLeaf R) (letTy R) R.ctors R.sorts 1000 d.e d.T else typedPart R.ctors R.sorts d.T

/-- The expression of `d` has a value of its type, with function values if `d.fn`, wherever the constraints of `R` hold,
and its variable is fresh for `R`. -/
def nameLetCheck (R : InputRead) (d : NamedLet) : Bool :=
  @sideTy ⟨false, [], []⟩ R noCond d.e d.T && Inox.Lowered.tyEq 1000 (erase d.T) d.T &&
    (if d.fn then fnLetTyped R d else shB R.program d.T && (foTy R.sorts (foSorts R.ctors R.sorts) d.T &&
      foKeys R.ctors R.sorts d.T)) &&
    !(R.vars.map Prod.fst).contains d.x && (R.funTys.lookup d.x).isNone &&
    R.query.all (fun q => !occurs_free d.x q && !occurs_free d.x (R.steppedOf q)) &&
    R.vars.all (fun q => !occurs_free_type d.x (R.tyOf q.1 q.2))

/-- `nameLetCheck` of each definition, in the input with the variables of those before it. -/
def nameLetsCheck (R : InputRead) : List NamedLet → Bool
  | [] => true
  | d :: ds => nameLetCheck R d && nameLetsCheck (R.nameLet d) ds

section
variable {O : Oracle}

/-- The values of an expression of `letLeaf` are of its type. -/
theorem letLeaf_sound (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) (htot : R.total = true) {vs : List Value}
    (h : InputSolution O R vs) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) {m : Int}
    {E : List Binding} (e : Expr) (T : Ty) (v : Value) (hd : letLeaf R e T = true)
    (hv : feval noGraph O R.program m (.Env [] bs) e = .Ok v) : O.has_type R.program (.Env [] E) v T = true := by
  unfold letLeaf at hd
  extract_lets inst at hd
  rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
  · rcases Bool.or_eq_true _ _ ▸ hd with hd | hd
    swap
    · obtain ⟨hs, hty⟩ := Bool.and_eq_true_iff.mp hd
      obtain ⟨w, m', hw', ht⟩ := side_value hO hRsp hTW h hbs noCond_holds (fun on => by cases on) hty
      have e1 := Inox.Bridge.val_le hO (le_max_left m m') hv
      have e2 := Inox.Bridge.val_le hO (le_max_right m m') hw'
      rw [e1] at e2
      cases e2
      exact (has_type_sh_tcv hO hTW hs E v).2 ht.1
    simp only [Bool.and_eq_true, Option.any_eq_true] at hd
    obtain ⟨⟨⟨⟨T, hT, hTT⟩, hc⟩, hvs⟩, -⟩ := hd
    obtain rfl := ebeq_sound hTT
    obtain ⟨gt, hgt, hA, hin⟩ := lamGtU_ext (instsOf_ok hO hTW) e
    obtain ⟨hV, hB⟩ := sideCtx_ok hO hTW h hbs hvs
    obtain ⟨w, m', hm', hw⟩ := hasTyE_sound (A := .none O) (evalOk_of_sound hO) ⟨_, gtOk_of_instances_ok hgt, hA⟩ _ tyAgree_nil
      (.inl fun _ _ _ => trivial) _ _ _ e bs hT ((lamsOk_none (O := O)).root (.inl fun _ _ _ => trivial)) rooted_self
      (fun x T a hx ha => (hV x T a hx ha).weak) hB (sideKnown_ok hO hTW h hbs noCond_holds e)
      (sideTys_ok hO hTW htot h hbs e)
    have hw' := Inox.Complete.feval_of_eval hO hRsp hTW hm'
    have e1 := Inox.Bridge.val_le hO (le_max_left m m') hv
    have e2 := Inox.Bridge.val_le hO (le_max_right m m') hw'
    rw [e1] at e2
    cases e2
    rwa [has_type_sameClosed hTW hc [] E] at hw
  · split at hd
    swap
    · cases hd
    next ps b Ts U =>
    obtain ⟨w, hw, hwt⟩ := named_value hO hRsp hTW h hbs hd
    rw [hw m] at hv
    cases hv
    exact hwt E

/-- The values of an expression of `fnLetTyped` are of its type. -/
theorem fnLet_typed (hO : O.Sound) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {d : NamedLet}
    (hd : fnLetTyped R d = true) (hE : erase d.T = d.T) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs)
    {v : Value} {m : Int} (hv : feval noGraph O R.program m (.Env [] bs) d.e = .Ok v) (ht : TCV O R.program d.T v)
    (E : List Binding) : O.has_type R.program (.Env [] E) v d.T = true := by
  unfold fnLetTyped at hd
  split at hd
  · next htot =>
    exact builtTy_sound (P := R.program) hO hRsp hTW (by simp [TotalFns, InputRead.program, htot])
      (fun _ => letLeaf_sound hO hRsp hTW htot h hbs) _ _ _ _ _ hd hv
  · next hpart =>
    exact typed_of_typedPart hO hTW (by simp [InputRead.program, Inox.Typing.PartialFns, hpart]) hd hE E ht

/-- Every solution of `R` extends to one of the input where a variable names a let of `nameLetCheck`: the
variable has the value that the let binds to it. -/
theorem inputSolution_nameLet (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) {R : InputRead}
    [KeepsAdmitted O R.program] [InterpsOk O R] (hTW : O.TypingWF R.program) {vs : List Value} (h : InputSolution O R vs) {d : NamedLet}
    (hd : nameLetCheck R d = true) {bs : List Binding} (hbs : bind_all (R.vars.map Prod.fst) vs = .Ok bs) :
    ∃ v cs, InputSolution O (R.nameLet d) (vs ++ [v]) ∧
      bind_all ((R.nameLet d).vars.map Prod.fst) (vs ++ [v]) = .Ok (bs ++ cs) ∧
      ∀ cs', LetAt O R.program (bs ++ cs ++ cs') (d.x, d.e) := by
  simp only [nameLetCheck, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hd
  obtain ⟨⟨⟨⟨⟨⟨hty, hE⟩, hk⟩, h1⟩, h2⟩, h3⟩, h4⟩ := hd
  have hE := Inox.Lowered.tyEq_eq _ _ _ hE
  let : ByResults := ⟨false, [], []⟩
  obtain ⟨v, m, hv, ht⟩ := side_value hO hRsp hTW h hbs noCond_holds (fun on => by cases on) hty
  have ht := ht.1
  have h1 : d.x ∉ R.vars.map Prod.fst := by simpa using h1
  have hfr : FreshFor R [d.x] := fun w hw => by
    rw [List.mem_singleton.mp hw]; exact ⟨h1, h2, fun q hq => (h3 q hq).1, h4⟩
  obtain ⟨⟨hvs, -⟩, hbs'⟩ := inputSolution_addTyped hTW h (ws := [d.x])
    (Ts := [d.T]) (xs := [v]) rfl
    (.cons ⟨fun hf => by
      rw [sigPlain_erased hE hf]
      exact ofTy_of_valTy_erase d.T _ (by rw [hE]; exact tcv_valTy ht),
      fun E => by
        split at hk
        · exact fnLet_typed hO hRsp hTW h hk hE hbs hv ht E
        · exact (has_type_sh_tcv hO hTW (Bool.and_eq_true_iff.mp hk).1 E v).2 ht⟩ .nil) hfr hbs
  -- the variable and the expression have the value in the extended environment
  have hx : lookup_var (bs ++ zipBinds [d.x] [v]) d.x = .Ok v := by
    rw [lookup_append_of_ne (keys_bind_all hbs _ h1)]
    simp [zipBinds, lookup_var]
  have he : ∀ {n : Int} {cs : List Binding}, m ≤ n → feval noGraph O R.program n (.Env [] (bs ++ cs)) d.e = .Ok v :=
    fun hn => by
      rw [← Inox.FLocal.feval_local (side_agree hbs (@sideTy_vars ⟨false, [], []⟩ _ _ _ _ hty) _) _]
      exact Inox.Bridge.val_le hO hn hv
  refine ⟨v, _, ⟨hvs, _, hbs', fun q hq => ?_⟩, hbs', fun cs' => ⟨m, v, ?_, ?_⟩⟩
  rotate_left
  · exact lookup_append_of_ok hx
  · rw [List.append_assoc]; exact he le_rfl
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.mp hq
    obtain ⟨n, hn⟩ := stepped_hold hO hEC hRsp hTW h hbs hq0
    replace hn := (ftruth_mono_allA hO (Asm.Le.refl _) (le_max_left n m) _ _).ok hn
    have hN : d.naming.HoldsUp noGraph O R.program [] (bs ++ zipBinds [d.x] [v]) :=
      ⟨m, fun n hn => ⟨v, hx, fun k hk => by
        rcases hk with rfl | hk
        · exact he hn
        · cases hk⟩⟩
    show ∃ n, ftruth noGraph O R.program n _ _ = _
    refine (Naming.lets_truth hO hN _ _).1 ⟨max n m, ?_⟩
    rw [← hn]
    refine ((Inox.FLocal.flocal_all Inox.FLocal.asmC_local _).2 _ (Nat.lt_succ_self _) _ [] _ _
      fun z hz => ?_).symm
    have hzx : z ∉ [d.x] := fun hm => by
      rw [List.mem_singleton.mp hm, (h3 _ hq0).2] at hz; cases hz
    exact (lookup_append_fresh hbs (lookup_zipBinds_not hzx)).symm
  · split at hq
    · cases hq
    next hf =>
    rw [ite_eq_right hf] at hk
    have hfo := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).2
    rw [List.mem_singleton.mp hq]
    refine ⟨m, ?_⟩
    show ftruth noGraph O R.program _ _ _ = _
    rw [ftruthA_leaf _ _ _ _ _ _ rfl, fevalA, he le_rfl, fevalA, env_vars, hx]
    simp only [value_eq_canonD (P := R.program) (T := d.T) hO.toSoundRest hfo.1 (.of_foKeys hfo.2) (tcv_valTy ht) (tcv_valTy ht),
      decide_true]
    rfl

theorem nameLetCheck_interps (R : InputRead) (is : List Interpretation) (d : NamedLet) :
    nameLetCheck { R with interps := is } d = nameLetCheck R d := by
  have h : fnLetTyped { R with interps := is } d = fnLetTyped R d := by
    have h : letLeaf { R with interps := is } = letLeaf R := by
      funext e T
      unfold letLeaf
      simp only [namedTyOk_interps]
      rfl
    unfold fnLetTyped
    rw [h]
    rfl
  unfold nameLetCheck
  rw [h]
  rfl

theorem nameLetsCheck_interps (is : List Interpretation) : ∀ (ds : List NamedLet) (R : InputRead),
    nameLetsCheck { R with interps := is } ds = nameLetsCheck R ds
  | [], _ => rfl
  | d :: ds, R => by
    simp only [nameLetsCheck, nameLetCheck_interps]
    rw [← nameLetsCheck_interps is ds (R.nameLet d)]
    rfl

theorem nameLets_program : ∀ (ds : List NamedLet) (R : InputRead),
    (R.nameLets ds).program = R.program ∧ (R.nameLets ds).total = R.total
  | [], _ => ⟨rfl, rfl⟩
  | d :: ds, R => nameLets_program ds (R.nameLet d)

theorem nameLets_len : ∀ (ds : List NamedLet) (R : InputRead),
    R.vars.length ≤ (R.nameLets ds).vars.length
  | [], _ => le_rfl
  | d :: ds, R => (show R.vars.length ≤ (R.nameLet d).vars.length by
      simp [InputRead.nameLet, InputRead.addVars]).trans (nameLets_len ds (R.nameLet d))

theorem nameLets_interps (is : List Interpretation) : ∀ (ds : List NamedLet) (R : InputRead),
    InputRead.nameLets { R with interps := is } ds = { R.nameLets ds with interps := is }
  | [], _ => rfl
  | d :: ds, R => nameLets_interps is ds (R.nameLet d)

/-- `R` has no solution, whatever the interpretations of its uninterpreted functions, where the input
with variables in the place of the lets of `nameLetsCheck` has none whose variables of `fnLets` have the values of
their expressions, as those of `ls` do. The function values of the first `n`
variables of `R` are of `CallsTyped`. -/
theorem no_solution_nameLets (hO : O.Sound) (hEC : O.ExtCoherent) (hRsp : O.Respects) (hTW : ∀ P, O.TypingWF P) {n : Nat}
    {Qv : List Interpretation → Prop} :
    ∀ (ds : List NamedLet) {R : InputRead} {ls : List (Id × Expr)}, nameLetsCheck R ds = true → n ≤ R.vars.length →
      (∀ (is : List Interpretation), InterpsOk O { R.nameLets ds with interps := is } →
        KeepsAdmitted O ({ R.nameLets ds with interps := is } : InputRead).program → Qv is →
        ∀ vs, InputRead.CallsTyped O { R.nameLets ds with interps := is } n
            (InputRead.bindsOf { R.nameLets ds with interps := is } vs) →
          (∀ bs, bind_all ((R.nameLets ds).vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ ls ++ fnLets ds,
            LetAt O ({ R.nameLets ds with interps := is } : InputRead).program (bs ++ cs) p) →
          ¬ InputSolution O { R.nameLets ds with interps := is } vs) →
      ∀ (is : List Interpretation), InterpsOk O { R with interps := is } →
        KeepsAdmitted O ({ R with interps := is } : InputRead).program → Qv is →
        ∀ vs, InputRead.CallsTyped O { R with interps := is } n
            (InputRead.bindsOf { R with interps := is } vs) →
          (∀ bs, bind_all (R.vars.map Prod.fst) vs = .Ok bs → ∀ cs, ∀ p ∈ ls,
            LetAt O ({ R with interps := is } : InputRead).program (bs ++ cs) p) →
          ¬ InputSolution O { R with interps := is } vs
  | [], _, ls, _, _, h => fun is hit hKA hq vs hcalls hls =>
    h is hit hKA hq vs hcalls fun bs hbs cs p hp => hls bs hbs cs p (by
      simpa only [fnLets, List.filter_nil, List.map_nil, List.append_nil] using hp)
  | d :: ds, R, ls, hd, hn, h => fun is hit hKA hq vs hcalls hls hs => by
    simp only [nameLetsCheck, Bool.and_eq_true] at hd
    obtain ⟨-, bs, hbs, -⟩ := id hs
    obtain ⟨v, cs, hv, hbs', hlet⟩ := inputSolution_nameLet hO hEC hRsp (R := { R with interps := is }) (hTW _) hs
      (d := d) (by rw [nameLetCheck_interps]; exact hd.1) hbs
    have hvars : (R.nameLet d).vars = R.vars ++ [(d.x, d.T)] := rfl
    refine no_solution_nameLets hO hEC hRsp hTW ds (R := R.nameLet d) (ls := ls ++ fnLets [d]) hd.2
      (by rw [hvars, List.length_append]; omega) (fun is hit hKA hq vs hc hl => h is hit hKA hq vs hc fun bs hb cs p hp =>
        hl bs hb cs p (by rwa [List.append_assoc, ← fnLets_cons]))
      is ⟨hit.typed, hit.fit⟩ hKA hq _ ?_ (fun bs2 hbs2 cs2 p hp => ?_) hv
    swap
    · rw [show bs2 = bs ++ cs from (Result.Ok.inj (hbs'.symm.trans hbs2)).symm]
      rcases List.mem_append.mp hp with hp | hp
      · rw [List.append_assoc]; exact hls bs hbs _ p hp
      · obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hp
        obtain rfl := List.mem_singleton.mp (List.mem_filter.mp hd').1
        exact hlet cs2
    rw [show InputRead.bindsOf { R with interps := is } vs = bs from bindsOf_eq hbs] at hcalls
    rw [show InputRead.bindsOf { R.nameLet d with interps := is } (vs ++ [v]) = bs ++ cs from bindsOf_eq hbs']
    refine callsTyped_vars (R := { R with interps := is }) rfl rfl rfl rfl rfl ?_ hbs hcalls
    show (R.nameLet d).vars.take n = R.vars.take n
    rw [hvars, List.take_append_of_le_length hn]

end

end Inox.Joined
