/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Lowered.LowersEval

namespace Inox.Lowered

open Inox.Semantics
open Inox.Encoded (IsPrim FunIn)

variable {Gs : Graph}

/-! ## The check -/

theorem LSig.at_self (S : LSig) (h : S.tenv = []) : S.at [] = S := by
  cases S; simp only [LSig.at] at h ⊢; rw [h]

/-- `lowers_eval` where no type parameters are in scope. -/
theorem lowers_eval0 (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none → G g = none)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.ctors C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval Gs O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval Gs O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hDk : CT.plain = false → ∀ c tps, CT.fk c tps = (S.kinds c tps).map (·.2)) (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : S.tenv = []) (n : Nat) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval Gs O Ps fuel env e = .Ok v)
    :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' CT ∧ ∃ B' : Int,
      (S.urefs = [] → B' ≤ max (max fuel 0 + 2) B) ∧
      ∀ fuel' : Int, max fuel B' ≤ fuel' → feval G O P fuel' env' e' = .Ok v' :=
  lowers_eval hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS n (Θ := [])
    (by rw [LSig.at_self S hS0]; exact h) B env env' hE (tyOk_nil _ _) fuel hf v hv

/-- `lowers_stuckC` where the type parameters have no types. -/
theorem lowers_stuck0 (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none → G g = none)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.ctors C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval Gs O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval Gs O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hDk : CT.plain = false → ∀ c tps, CT.fk c tps = (S.kinds c tps).map (·.2)) (hPS : PartialOk Gs G O Ps P S C Cd CT) (hpS : partialFns Ps = true)
    (hS0 : S.tenv = []) {Γ : Id → Option (Expr × LK)} {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) {B : Int} {env env' : Env}
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) {fuel : Int}
    (hs : feval Gs O Ps fuel env e = .Stuck) :
    ∃ m : Int, feval G O P m env' e' = .Stuck :=
  lowers_stuckC hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS hpS (Θ := [])
    (by rw [LSig.at_self S hS0]; exact h) hE (tyOk_nil _ _) hs

/-- `lowers_eval0` with a bound of the fuel uniform in the values, where no refinement of a
result is assumed. -/
theorem lowers_eval0U (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none → G g = none)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.ctors C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval Gs O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval Gs O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hDk : CT.plain = false → ∀ c tps, CT.fk c tps = (S.kinds c tps).map (·.2)) (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : S.tenv = []) (hNR : S.urefs = []) (n : Nat) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval Gs O Ps fuel env e = .Ok v)
    :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' CT ∧
      ∀ fuel' : Int, max (max fuel 0 + 2) B ≤ fuel' → feval G O P fuel' env' e' = .Ok v' := by
  obtain ⟨hk, v', rv, B', hB, e⟩ :=
    lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS hS0 n h B env env' hE
      fuel hf v hv
  have := hB hNR
  exact ⟨hk, v', rv, fun f hf => e f (by omega)⟩

/-- `lowers_eval0` with some bound of the fuel, refinements of results assumed or not. -/
theorem lowers_eval0N (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs Ps P S) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.funs f o = some (g, ks, k) → Gs f = none → G g = none)
    (hSrc : Source Gs G O Ps P S C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.ctors C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hRef : ∀ f xs r pred, S.urefs.lookup f = some (xs, r, pred) → ∀ c g ks k,
      S.unints f = some (c, g) → S.apps g = some (ks, k) → ∀ fuel vs v,
      Has S.kinds Cd (.tuple ks) (.TupleV vs) →
      unintEval Gs O Ps fuel f vs = .Ok v → ∃ fuel0 bs, bind_all xs vs = .Ok bs ∧
        feval Gs O Ps fuel0 (.Env [] (.Binding r v :: bs)) pred = .Ok (.BoolV true) ∧
        ∀ t, S.rtyp f = some t → Inox.Encoded.IsPrim v = true ∧
          ∃ gt, G t = some gt ∧ gt [v] = .Ok (.BoolV true))
    (hMerge : MapsOk G O P S)
    (hBase : S.urefs ≠ [] → BaseSound Gs G O Ps P C Cd S CT)
    (hDk : CT.plain = false → ∀ c tps, CT.fk c tps = (S.kinds c tps).map (·.2))
    (hPS : PartialOk Gs G O Ps P S C Cd CT)
    (hS0 : S.tenv = []) (n : Nat) {Γ : Id → Option (Expr × LK)}
    {e e' : Expr} {k : LK}
    (h : Lowers S Γ e e' k) (B : Int) (env env' : Env)
    (hE : EnvOk G O P S.ctors C S.kinds Cd B Γ env env' CT) (fuel : Int)
    (hf : fuel ≤ n)
    (v : Value) (hv : feval Gs O Ps fuel env e = .Ok v)
    :
    Has S.kinds Cd k v ∧ ∃ v' : Value, VK S.ctors C k v v' CT ∧
      ∃ N : Int, ∀ fuel' : Int, N ≤ fuel' → feval G O P fuel' env' e' = .Ok v' := by
  obtain ⟨hk, v', rv, B', -, e⟩ :=
    lowers_eval0 hO hTW hF hC hG hSrc hApp hUn hUnT hGF hLamC hInl hRef hMerge hBase hDk hPS hS0 n h B env env' hE
      fuel hf v hv
  exact ⟨hk, v', rv, max fuel B', e⟩

/-- The lowering of `S.base` is sound where the functions of `S.rfuns` are lowered with it. -/
theorem base_sound (hO : O.Sound) {PW : Program} (hTW : O.TypingWF PW) (hF : Funs Gs Ps P S.base) (hC : Ctors Ps P S)
    (hG : ∀ f o g ks k, S.rfuns f o = some (g, ks, k) → Gs f = none → G g = none)
    (hSrc : Source Gs G O Ps P S.base C Cd CT)
    (hApp : ∀ g ks k, S.apps g = some (ks, k) → ∀ w, Cd g w →
      ∀ j B, codesAt CT g C j = some B → B w →
      ∀ vs vs', Has S.kinds Cd (.tuple ks) (.TupleV vs) → VKs S.ctors C ks vs vs' CT →
        ∀ fuel r, fapply Gs O Ps fuel w vs = .Ok r → Has S.kinds Cd k r ∧
          ∃ r', VK S.ctors C k r r' CT ∧ ∃ gg, G g = some gg ∧ gg (.IntV j :: vs') = .Ok r')
    (hUn : ∀ f c g, S.unints f = some (c, g) → ∀ fuel vs r, unintEval Gs O Ps fuel f vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j) ∧
        (∀ t, S.utyp f = some t →
          ∃ gt, G t = some gt ∧ gt [.IntV j] = .Ok (.BoolV true)) ∧
        ∀ t, S.restyp f t = true → ∀ ks k, S.apps g = some (ks, k) →
          Has S.kinds Cd (.tuple ks) (.TupleV vs) →
          ∀ v', VK S.ctors C k r v' CT →
          ∃ gt, G t = some gt ∧ gt [v'] = .Ok (.BoolV true))
    (hUnT : ∀ f θ c g, S.unintsT f θ = some (c, g) → ∀ fuel vs r,
      unintEvalAt Gs O Ps fuel f θ vs = .Ok r →
      ∃ w j B, Cd g w ∧ codesAt CT g C j = some B ∧ B w ∧ fapply Gs O Ps fuel w vs = .Ok r ∧
        ∃ gc, G c = some gc ∧ gc [] = .Ok (.IntV j))
    (hGF : ∀ f g ks k, S.gfuns f = some (g, ks, k) → ∀ fuel tps tenv vs v,
      Has S.kinds (Cd) (.tuple ks) (.TupleV vs) →
      fcall Gs O Ps fuel f tps tenv vs = .Ok v →
      Has S.kinds (Cd) k v ∧ ∃ gg, G g = some gg ∧ gg vs = .Ok v)
    (hLamC : ValuesOk CT S C Cd Gs G O Ps)
    (hInl : ∀ f ps b, S.inl f = some (ps, b) → ∃ tparams, FunIn f tparams ps b Ps ∧
      ∀ ts, S.inlT f = some ts → ts = tparams)
    (hDk : CT.plain = false → ∀ c tps, CT.fk c tps = (S.kinds c tps).map (·.2))
    (hPS : PartialOk Gs G O Ps P S C Cd CT) :
    BaseSound Gs G O Ps P C Cd S CT := by
  intro n Γ e e' k h B env env' hE fuel v hv
  obtain ⟨hk, v', rv, B', -, e2⟩ := lowers_eval0 (S := S.base) hO hTW hF
    ⟨hC.ctor, hC.ctorInj, hC.ctor1, hC.fieldInj, hC.field1, hC.targs, hC.kinds, hC.inv, hC.noEq, hC.eqKinds, hC.quotF, hC.partialP, hC.totalP, hC.noInv, hC.tctor⟩ hG hSrc hApp hUn hUnT hGF ⟨hLamC.lam, hLamC.typ⟩ hInl
    (fun f xs r pred h => by simp [LSig.base] at h)
    ⟨fun g kk h => by simp [LSig.base] at h, fun g h => by simp [LSig.base] at h,
      fun g o h => by simp [LSig.base] at h⟩ (fun h => absurd rfl h) hDk hPS rfl fuel.toNat
    ((lowers_sound _ n).1 _ _ _ _ h) B env env' hE fuel (Int.self_le_toNat fuel) v hv
  exact ⟨hk, v', rv, max fuel B', fun f hf => e2 f hf⟩

end Inox.Lowered
