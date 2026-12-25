/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Rules.LamReach
public import Inox.Rules.EqTab
public import Inox.Rules.ReachTab
public import Inox.Rules.Coverage.Units

@[expose] public section

/-!
# The calls in the bodies of lambdas, with what is known in tables

`lamCalls` collects what each guard makes known (`Paths.knowLam`), each time from scratch: it reads the
definitions to put in place out of all those of the certificate for each term, and it compares each
literal with all others. `lamCallsOnce` reads the definitions once, keeps the terms with these in
place and the literals in tables, and collects what doesn't depend on the calls found so far once
for each guard. The compiler uses it for `lamCalls` (`lamCalls_eq_once`).
-/

namespace Inox.Rules

open Eo SmtEval Smtm Logos Inox.Bridge Inox.Fresh Inox.Extend
open Inox.Rules.Coverage (LitSet)

/-! ## Lists of literals -/

/-- The table of the literals `K`. -/
def litSet (K : List (SmtTerm × Bool)) (m : LitSet := {}) : LitSet := K.foldl LitSet.add m

theorem litSet_of : ∀ {K S : List (SmtTerm × Bool)} {m : LitSet}, m.Of S → (litSet K m).Of (S ++ K)
  | [], S, m, h => by simpa [litSet] using h
  | k :: K, S, m, h => by
    have h' : (m.add k).Of (S ++ [k]) := fun l => by
      rw [LitSet.has_add, h, List.mem_append, List.mem_singleton, or_comm]
    simpa [litSet] using litSet_of (K := K) h'

theorem litSet_nil : LitSet.Of {} [] := fun l => by
  obtain ⟨t, v⟩ := l
  cases v <;> simp [LitSet.has, LitSet.side]

theorem has_eq_contains {m : LitSet} {S : List (SmtTerm × Bool)} (h : m.Of S) (l : SmtTerm × Bool) :
    m.has l = S.contains l := by
  rw [Bool.eq_iff_iff, h, List.contains_iff_mem]

/-- The literals of `K` that `m` doesn't have, each once, after the reverse of `acc`. -/
def dedupGo : List (SmtTerm × Bool) → LitSet → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | [], _, acc => acc.reverse
  | k :: K, m, acc => if m.has k then dedupGo K m acc else dedupGo K (m.add k) (k :: acc)

/-- `List.eraseDups`, with the literals in a table. -/
def dedupLits (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) := dedupGo K {} []

theorem dedupGo_eq : ∀ (K : List (SmtTerm × Bool)) {m : LitSet} {acc : List (SmtTerm × Bool)}, m.Of acc →
    dedupGo K m acc = List.eraseDupsBy.loop (· == ·) K acc
  | [], _, _, _ => rfl
  | k :: K, m, acc, h => by
    have hc : acc.any (k == ·) = m.has k := by
      rw [has_eq_contains h, List.contains_eq_any_beq]
    unfold dedupGo List.eraseDupsBy.loop
    rw [hc]
    cases hk : m.has k
    · exact dedupGo_eq K fun l => by rw [LitSet.has_add, h, List.mem_cons]
    · exact dedupGo_eq K h

theorem dedupLits_eq (K : List (SmtTerm × Bool)) : dedupLits K = K.eraseDups :=
  dedupGo_eq K litSet_nil

theorem known_isNone (K : List (SmtTerm × Bool)) (t : SmtTerm) :
    (known K t).isNone = (!K.contains (t, true) && !K.contains (t, false)) := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    obtain ⟨u, v⟩ := k
    unfold known
    by_cases h : u = t
    · subst h; cases v <;> simp
    · have h' : ¬ t = u := fun e => h e.symm
      simp [h, h', ih]

/-! ## The definitions -/

/-- The definitions whose conditions are Booleans, with the conjuncts of these. -/
def boolDefs (p : Paths) : List (SmtTerm × List SmtTerm) :=
  p.defs.filterMap fun d =>
    if decide (__smtx_typeof d.2 = SmtType.Bool) then some (d.1, conjuncts d.2) else none

/-- `Paths.withDefined`, where `ds` are the definitions of `boolDefs` and `m` has the literals `K`. -/
def withDefinedM (ds : List (SmtTerm × List SmtTerm)) :
    Nat → LitSet → List (SmtTerm × Bool) → LitSet × List (SmtTerm × Bool)
  | 0, m, K => (m, K)
  | n + 1, m, K =>
    let new := ds.filterMap fun d =>
      if !m.has (d.1, true) && !m.has (d.1, false) &&
        d.2.all fun t => decide (t = .Boolean true) || m.has (t, true) then some (d.1, true) else none
    if new.isEmpty then (m, K) else withDefinedM ds n (litSet new m) (K ++ new)

theorem withDefinedM_spec (p : Paths) : ∀ (n : Nat) {m : LitSet} {K : List (SmtTerm × Bool)}, m.Of K →
    (withDefinedM (boolDefs p) n m K).1.Of (p.withDefined n K) ∧
      (withDefinedM (boolDefs p) n m K).2 = p.withDefined n K
  | 0, _, _, h => ⟨h, rfl⟩
  | n + 1, m, K, h => by
    have hnew : ((boolDefs p).filterMap fun d =>
        if !m.has (d.1, true) && !m.has (d.1, false) &&
          d.2.all fun t => decide (t = .Boolean true) || m.has (t, true) then some (d.1, true) else none) =
        (p.defs.filter fun d => (known K d.1).isNone &&
          conjunctsTrueIn K (.Boolean true) d.2).map fun d => (d.1, true) := by
      rw [boolDefs, List.filterMap_filterMap, ← List.filterMap_eq_filter, List.map_filterMap]
      refine List.filterMap_congr fun d _ => ?_
      have ht : termTrueIn K (.Boolean true) =
          fun t => decide (t = .Boolean true) || K.contains (t, true) := by
        funext t; simp [termTrueIn]
      simp only [has_eq_contains h, known_isNone, conjunctsTrueIn, ht]
      by_cases ht : __smtx_typeof d.2 = SmtType.Bool
      · simp only [ht, decide_true, ite_true, Option.bind_some, Bool.true_and, Option.guard]
        split <;> rfl
      · simp [ht, Option.guard]
    unfold withDefinedM Paths.withDefined
    simp only [hnew, List.isEmpty_map]
    generalize p.defs.filter _ = new
    cases new with
    | nil => exact ⟨h, rfl⟩
    | cons d new => exact withDefinedM_spec p n (litSet_of h)

/-- The terms `ts` with what `f` makes of them, in a table. -/
def tabOf (f : SmtTerm → SmtTerm) (ts : List SmtTerm) : Std.HashMap SmtTerm SmtTerm :=
  ts.foldl (fun m t => if m.contains t then m else m.insert t (f t)) ∅

/-- `f`, reading its value out of the table where that has it. -/
@[inline] def byTab (f : SmtTerm → SmtTerm) (m : Std.HashMap SmtTerm SmtTerm) (t : SmtTerm) : SmtTerm :=
  match m[t]? with
  | some u => u
  | none => f t

theorem byTab_tabOf (f : SmtTerm → SmtTerm) (ts : List SmtTerm) : byTab f (tabOf f ts) = f := by
  have h : ∀ (ts : List SmtTerm) (m : Std.HashMap SmtTerm SmtTerm), (∀ t u, m[t]? = some u → u = f t) →
      ∀ t u, (ts.foldl (fun m t => if m.contains t then m else m.insert t (f t)) m)[t]? = some u →
        u = f t := by
    intro ts
    induction ts with
    | nil => exact fun _ h => h
    | cons a ts ih =>
      intro m hm
      refine ih _ fun t u hu => ?_
      dsimp only at hu
      split at hu
      · exact hm t u hu
      · rw [Std.HashMap.getElem?_insert] at hu
        split at hu
        · next he => rw [← eq_of_beq he]; exact (Option.some.inj hu).symm
        · exact hm t u hu
  funext t
  unfold byTab
  split
  · next u hu => exact h ts ∅ (by simp) t u hu
  · rfl

/-! ## What is known -/

/-- What `Paths.knowEq` makes known whatever the calls: `K` with the constants whose definitions
hold, and that with the definitions in place, the definitions, and the terms of `hs` with these in
place. `ds` are the definitions of `boolDefs`, and `nm` puts definitions in place. -/
def knowPre (ds : List (SmtTerm × List SmtTerm)) (nm : SmtTerm → SmtTerm)
    (eqs : List (SmtTerm × Bool)) (K : List (SmtTerm × Bool)) :
    List (SmtTerm × Bool) × List (SmtTerm × Bool) :=
  let (m, K) := withDefinedM ds 8 (litSet K) K
  (K, (K ++ (K.map fun k => (nm k.1, k.2)).filter fun k => !m.has k) ++ eqs)

/-- `fieldAlts`, where `same` gives the terms that the literals make the same. -/
def fieldAltsBy (same : SmtTerm → List SmtTerm) : SmtTerm → List SmtTerm
  | .Apply (.DtSel s d i j) a =>
    ((same a ++ fieldAltsBy same a).filterMap (selArg s d i j)).flatMap fun t => t :: same t
  | _ => []

theorem fieldAltsBy_eq (K : List (SmtTerm × Bool)) (t : SmtTerm) : fieldAltsBy (sameAs K) t = fieldAlts K t := by
  induction t using fieldAlts.induct with
  | case1 s d i j a ih => simp only [fieldAltsBy, fieldAlts, ih]
  | case2 t h => rw [fieldAltsBy, fieldAlts] <;> exact h

/-- `altEqs`, which reads the equalities of `K` once. -/
def altEqsM (K : List (SmtTerm × Bool)) (hs : List SmtTerm) : List (SmtTerm × Bool) :=
  let ps := eqPairs K
  let n := ps.length
  let T := eqTab ps
  let same := fun t => if valueSortB t then T.same ps n t else []
  hs.flatMap fun h => (same h ++ fieldAltsBy same h).map fun w => (.eq h w, true)

theorem altEqsM_eq : altEqsM = altEqs := by
  funext K hs
  simp only [altEqsM, eqTab_same]
  exact List.flatMap_congr fun h _ => congrArg _ (congrArg _ (fieldAltsBy_eq K h))

/-- `Paths.knowEq`, after `knowPre`, where `T` is the table of the calls (`callIdx`). -/
def knowPost (p : Paths) (T : CallIdx) (hs : List SmtTerm)
    (K : List (SmtTerm × Bool) × List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  let m := LitO.over (litMap K.1)
  let K' := K.2 ++
    ((hs.filter fun h => T.called m h || T.by p.alls m K.1 h).filterMap (eqInstOfCall? p.eqs)).map (·, true)
  dedupLits (K' ++ altEqsM K' hs)

/-- The equations that `Paths.knowEq` adds for the definitions and the terms of `hs`. -/
def defEqsOf (p : Paths) (nm : SmtTerm → SmtTerm) (hs : List SmtTerm) : List (SmtTerm × Bool) :=
  p.defs.map (fun d => (.eq d.1 d.2, true)) ++
    (hs.filter valueSortB).map (fun h => (.eq h (nm h), true))

/-- The table of the calls `J` for `p` and the lambdas `qs`. -/
abbrev Paths.idx (p : Paths) (D : List Data) (qs : List LamCode) (J : List (SmtTerm × SmtTerm)) : CallIdx :=
  callIdx D qs (baseWalks p) (bodyWalk (eqBodies p.eqs)) J

theorem knowPost_eq (p : Paths) (D : List Data) (qs : List LamCode) (J : List (SmtTerm × SmtTerm)) (hs : List SmtTerm)
    (K : List (SmtTerm × Bool)) :
    knowPost p (Paths.idx p D qs J) hs (knowPre (boolDefs p) p.norm (defEqsOf p p.norm hs) K) = p.knowEq J hs K := by
  obtain ⟨h1, h2⟩ := withDefinedM_spec p 8 (litSet_of (K := K) litSet_nil)
  unfold knowPost knowPre Paths.knowEq Paths.withNorm
  simp only [List.nil_append] at h1 h2
  generalize withDefinedM (boolDefs p) 8 (litSet K) K = r at h1 h2
  obtain ⟨m, K1⟩ := r
  dsimp only at h1 h2
  subst h2
  simp only [dedupLits_eq, has_eq_contains h1, defEqsOf, List.append_assoc, callIdx_called D qs J _ _ (LitO.over_of _),
    callIdx_by p D qs J (LitO.over_of _),
    altEqsM_eq]

/-- `Paths.lamEqs`, where `nm` puts definitions in place. -/
def lamEqsBy (nm : SmtTerm → SmtTerm) (D : List Data) (S : List Sig) (qs : List LamCode)
    (T : CallIdx) (K : List (SmtTerm × Bool)) : List (SmtTerm × Bool) :=
  ((T.lamApps D qs (LitO.over (litMap K)) K).filter fun a => noBinder (a.1.bodyT D S)).flatMap fun a =>
    let b := substSmt (a.1.subst D a.2) (a.1.bodyT D S)
    [(.eq (a.1.call D (a.1.code :: a.2)) b, true), (.eq (a.1.call D (a.1.code :: a.2)) (nm b), true)]

/-- `Paths.lamIn`, with the literals in tables. -/
def lamInM (nm : SmtTerm → SmtTerm) (D : List Data) (S : List Sig) (qs : List LamCode)
    (T : CallIdx) (hs : List SmtTerm) :
    Nat → List (SmtTerm × Bool) → List (SmtTerm × Bool)
  | 0, K => K
  | n + 1, K =>
    let L := lamEqsBy nm D S qs T K
    if L.isEmpty then K else
    let m := litSet K
    let E := L.filter fun e => !m.has e
    if E.isEmpty then K else lamInM nm D S qs T hs n (dedupLits ((K ++ E) ++ altEqsM (K ++ E) hs))

theorem lamInM_eq (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) (hs : List SmtTerm) : ∀ (n : Nat) (K : List (SmtTerm × Bool)),
      lamInM p.norm D S qs (Paths.idx p D qs J) hs n K = p.lamIn D S qs J hs n K
  | 0, _ => rfl
  | n + 1, K => by
    have hm : (litSet K).Of K := by simpa using litSet_of (K := K) litSet_nil
    have hl : lamEqsBy p.norm D S qs (Paths.idx p D qs J) K = p.lamEqs D S qs J K := by
      simp only [lamEqsBy, callIdx_lamApps D qs J _ _ (LitO.over_of _)]
      rfl
    unfold lamInM Paths.lamIn
    simp only [hl, has_eq_contains hm, dedupLits_eq, altEqsM_eq, lamInM_eq p D S qs J hs n]
    split
    · next h => simp [List.isEmpty_iff.mp h]
    · rfl

/-! ## The calls -/

/-- `lamStep`, where `KK` gives the cases of the guard, each after `knowPre`, and `mk` the table of the
calls. -/
def lamStepM (p : Paths) (mk : List (SmtTerm × SmtTerm) → CallIdx) (nm : SmtTerm → SmtTerm) (D : List Data)
    (S : List Sig) (qs : List LamCode) (hs : List SmtTerm) (J : List (SmtTerm × SmtTerm) × CallIdx)
    (g : SmtTerm) (cs : List SmtTerm)
    (KK : Thunk (List (List (List (SmtTerm × Bool) × List (SmtTerm × Bool))))) :
    List (SmtTerm × SmtTerm) × CallIdx :=
  let T := J.2
  let new := cs.filter fun c => !(T.guards.getD c []).contains g
  if new.isEmpty then J
  else
    let KK := KK.get.map fun Ks => Ks.map fun K =>
      let K := lamInM nm D S qs T hs J.1.length (knowPost p T hs K)
      let m := LitO.over (litMap K)
      (K, m, lamWalks D S (T.lamApps D qs m K))
    let E := (new.filter fun c => KK.any fun Ks => Ks.all fun (K, m, ls) =>
      T.lamBy p.alls m K ls c || T.lamBy p.alls m K ls (spine (smtHead c) ((smtArgs c).map nm)) ||
        T.lamBy p.alls m K ls (p.pickCall K c)).flatMap fun c =>
        [(g, c), (g, spine (smtHead c) ((smtArgs c).map nm))]
    if E.isEmpty then J else
      let J' := E ++ J.1
      (J', mk J')

/-- The cases of the guard `g`, each after `knowPre`. -/
def casesPre (p : Paths) (hs : List SmtTerm) (g : SmtTerm) :
    List (List (List (SmtTerm × Bool) × List (SmtTerm × Bool))) :=
  (p.casesOf g).map fun Ks => Ks.map (knowPre (boolDefs p) p.norm (defEqsOf p p.norm hs))

theorem lamStepM_eq (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (hs : List SmtTerm) (J : List (SmtTerm × SmtTerm)) (g : SmtTerm) (cs : List SmtTerm) :
    lamStepM p (Paths.idx p D qs) p.norm D S qs hs (J, Paths.idx p D qs J) g cs (Thunk.mk fun _ => casesPre p hs g) =
      (lamStep p D S qs hs J g cs, Paths.idx p D qs (lamStep p D S qs hs J g cs)) := by
  unfold lamStepM lamStep
  simp only [callIdx_guards, Thunk.get, casesPre, List.map_map, Function.comp_def, List.any_map, List.all_map,
    knowPost_eq, lamInM_eq, Paths.knowLam, callIdx_lamApps D qs J _ _ (LitO.over_of _),
    callIdx_lamBy p D S qs J (LitO.over_of _), Paths.normCall]
  split
  · rfl
  · split
    · next h => rw [List.isEmpty_iff.mp h]; rfl
    · rfl

/-- `lamIter`, where the calls `gs` come with the cases of their guards. -/
def lamIterM (p : Paths) (mk : List (SmtTerm × SmtTerm) → CallIdx) (nm : SmtTerm → SmtTerm) (D : List Data)
    (S : List Sig) (qs : List LamCode) (hs : List SmtTerm)
    (gs : List (SmtTerm × List SmtTerm ×
      Thunk (List (List (List (SmtTerm × Bool) × List (SmtTerm × Bool)))))) :
    Nat → List (SmtTerm × SmtTerm) × CallIdx → List (SmtTerm × SmtTerm)
  | 0, J => J.1
  | n + 1, J =>
    let J' := gs.foldl (fun J g => lamStepM p mk nm D S qs hs J g.1 g.2.1 g.2.2) J
    if J'.1.length = J.1.length then J.1 else lamIterM p mk nm D S qs hs gs n J'

theorem lamIterM_eq (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (hs : List SmtTerm) (gs : List (SmtTerm × List SmtTerm)) :
    ∀ (n : Nat) (J : List (SmtTerm × SmtTerm)),
      lamIterM p (Paths.idx p D qs) p.norm D S qs hs
          (gs.map fun g => (g.1, g.2, Thunk.mk fun _ => casesPre p hs g.1)) n (J, Paths.idx p D qs J) =
        lamIter p D S qs hs gs n J
  | 0, _ => rfl
  | n + 1, J => by
    have h : ∀ (gs : List (SmtTerm × List SmtTerm)) (J : List (SmtTerm × SmtTerm)),
        gs.foldl (fun J g => lamStepM p (Paths.idx p D qs) p.norm D S qs hs J g.1 g.2
          (Thunk.mk fun _ => casesPre p hs g.1)) (J, Paths.idx p D qs J) =
        (gs.foldl (fun J g => lamStep p D S qs hs J g.1 g.2) J,
          Paths.idx p D qs (gs.foldl (fun J g => lamStep p D S qs hs J g.1 g.2) J)) := by
      intro gs
      induction gs with
      | nil => exact fun _ => rfl
      | cons g gs ih => intro J; rw [List.foldl_cons, lamStepM_eq, ih]; rfl
    unfold lamIterM lamIter
    simp only [List.foldl_map, h, lamIterM_eq p D S qs hs gs n]

/-- The pairs `J`, where equal terms are one object. -/
def shareP (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  let m := memoOf id (J.map Prod.fst ++ J.map Prod.snd)
  J.map fun j => (memoGet id m j.1, memoGet id m j.2)

theorem shareP_eq (J : List (SmtTerm × SmtTerm)) : shareP J = J := by
  simp [shareP, memoGet_eq]

/-- `lamCalls`, which reads the definitions and the bodies of the calls once, and collects what the cases of a guard make known
whatever the calls once. -/
def lamCallsOnce (r : TermSteps) (p : Paths) (D : List Data) (S : List Sig) (qs : List LamCode)
    (J : List (SmtTerm × SmtTerm)) : List (SmtTerm × SmtTerm) :=
  if qs.isEmpty || !dataCheck D then J
  else
    let gs := ofHeads (callHeads p D S qs J) (byGuard (callCands r))
    let σ := p.binds
    let nm0 := fun t => flatT (normT σ 8 t)
    let hs := appliedValues p D qs
      ((r.facts.map __eo_to_smt).flatMap appTerms ++ p.defs.flatMap fun d => appTerms d.2)
    let gs := gs.map fun g => (g.1, g.2, p.casesOf g.1)
    let tab := tabOf nm0 (p.K0.map Prod.fst ++ p.defs.map Prod.fst ++
      gs.flatMap fun g => (g.2.2.flatMap fun Ks => Ks.flatMap fun K => K.map Prod.fst) ++ g.2.1.flatMap smtArgs)
    let nm := byTab nm0 tab
    let ds := boolDefs p
    let eqs := defEqsOf p nm hs
    let J := shareP (J ++ J.map fun j => (j.1, spine (smtHead j.2) ((smtArgs j.2).map nm)))
    let es := eqBodies p.eqs
    let bs := baseWalks p
    let ws := memoOf (bodyWalk es) (J.map Prod.snd)
    let qs := ((qs.filter (lamCodeB D S)).map (LamCode.norm p)).filter (lamCodeB D S)
    let mk := fun J => callIdx D qs bs (memoGet (bodyWalk es) ws) J
    lamIterM p mk nm D S qs hs
      (gs.map fun g => (g.1, g.2.1, Thunk.mk fun _ => g.2.2.map fun Ks => Ks.map (knowPre ds nm eqs)))
      gs.length (J, mk J)

@[csimp] theorem lamCalls_eq_once : @lamCalls = @lamCallsOnce := by
  funext r p D S qs J
  have hn : (fun t => flatT (normT p.binds 8 t)) = p.norm := rfl
  unfold lamCalls lamCallsOnce
  simp only [hn, byTab_tabOf, memoGet_eq, shareP_eq, List.map_map, List.length_map, Function.comp_def]
  split
  · rfl
  · exact (lamIterM_eq p D S _ _ _ _ _).symm

end Inox.Rules
