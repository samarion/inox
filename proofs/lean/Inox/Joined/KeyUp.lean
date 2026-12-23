/- Copyright 2009-2026 EPFL, Lausanne -/
import Inox.Joined.ForallData
import Inox.Joined.ElemLow
import Inox.Lowered.RightNorm

/-!
# Every value of the type of an element is what a value of the input is lowered to

The elements of a set of the query, and the keys and the values of its maps, are of the type `lowTy`
that the type `A` of the input is lowered to. Each value of this type is what some value of the input
is lowered to at the kind of `A` (`ek_up`), as each value of the datatypes that wrap the values of
type parameters is, and of those of the sorts that are matched with a datatype (`DataUp`). So the keys
of the maps of a value of the query are distinct, and are what values are lowered to (`entries_ek`).
-/

namespace Inox.Joined

open Inox.Semantics Inox.Lowered Inox.Bridge
open Inox.Encoded (IsPrim)

/-- The values, smaller than `n`, of the datatypes of the query that the datatypes of `ds` and `dk` are
lowered to, and those of the datatypes of the wrappers of type parameters, are what first-order values
are lowered to. -/
structure DataUp (O : Oracle) (P : Program) (K : CMap) (C : Codes) (CT : DCodes)
    (τ τs : List (Id × Id)) (ds : Insts) (dk : Id → List Ty → Bool) (M : List (Ty × Id)) (n : Nat) :
    Prop where
  data : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → dk s Us = true → ∀ E w, sizeOf w < n →
    O.has_type P E w (.ADTType (lowData M s Us) []) = true → ∃ x, FoV x ∧ VK K C e x w CT
  wrap : ∀ a c s, τ.lookup a = some c → τs.lookup a = some s → ∀ E w,
    O.has_type P E w (.ADTType s []) = true → ∃ i tps, w = .ADTV c tps [.IntV i]

mutual
/-- The type `A` of elements holds no rounding modes, whose bit-vectors aren't all codes of one, its
type parameters have a datatype, and its datatypes are of `dk`. -/
def upTy (τs : List (Id × Id)) (dk : Id → List Ty → Bool) : Ty → Bool
  | .RoundingModeType => false
  | .TypeParameter a => (τs.lookup a).isSome
  | .ADTType s Us => dk s Us
  | .RefinementType _ T _ => upTy τs dk T
  | .TupleType Ts => upTys τs dk Ts
  | .SetType A => upTy τs dk A
  | .MapType A B => upTy τs dk A && upTy τs dk B
  | _ => true
/-- `upTy` of each type. -/
def upTys (τs : List (Id × Id)) (dk : Id → List Ty → Bool) : List Ty → Bool
  | [] => true
  | T :: Ts => upTy τs dk T && upTys τs dk Ts
end

/-- Lists of values that values are related to. -/
theorem exists_preimages {R : Value → Value → Prop} : ∀ {ws : List Value},
    (∀ w ∈ ws, ∃ x, FoV x ∧ R x w) → ∃ xs, List.Forall₂ (fun x w => FoV x ∧ R x w) xs ws
  | [], _ => ⟨[], .nil⟩
  | _ :: _, h =>
    let ⟨x, hx⟩ := h _ (.head _)
    let ⟨xs, hs⟩ := exists_preimages fun w hw => h w (.tail _ hw)
    ⟨x :: xs, .cons hx hs⟩

theorem pm_of_forall₂ {R : Value → Value → Prop} {xs ws : List Value} (h : List.Forall₂ R xs ws) :
    Pm R xs ws := by
  induction h with
  | nil => exact ⟨by simp, by simp⟩
  | cons h _ ih =>
    refine ⟨fun x hx => ?_, fun w hw => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, .head _, h⟩
      · obtain ⟨w, hw, r⟩ := ih.1 x hx; exact ⟨w, .tail _ hw, r⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact ⟨_, .head _, h⟩
      · obtain ⟨x, hx, r⟩ := ih.2 w hw; exact ⟨x, .tail _ hx, r⟩

theorem foV_of_forall₂ {R : Value → Value → Prop} {xs ws : List Value}
    (h : List.Forall₂ (fun x w => FoV x ∧ R x w) xs ws) : ∀ x ∈ xs, FoV x := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih x hx

/-- A map is what one is lowered to where its keys and its values are what values are lowered to. -/
theorem lookRel_unmap {Rk Rw : Value → Value → Prop} (hk : KeepsD Rk) {ua ub : Value → Value}
    {es : List MapEntry} {d : Value}
    (h : ∀ a b, MapEntry.MapEntry a b ∈ es → FoV (ua a) ∧ Rk (ua a) a ∧ Rw (ub b) b)
    (hd : Rw (ub d) d) :
    LookRel Rk Rw (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e))) (ub d) es d := by
  have key : ∀ {a}, FoV (ua a) → Rk (ua a) a →
      mget (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e))) (ub d) (ua a) =
        ub (mget es d a) := by
    intro a fa ra
    have hcls : keyCls (canonD (ua a))
        (es.map fun e => MapEntry.MapEntry (ua (entryKey e)) (ub (entryVal e))) =
        (keyCls (canonD a) es).map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e)) := by
      simp only [keyCls, List.filter_map]
      congr 1
      refine List.filter_congr fun e he => ?_
      obtain ⟨b, w⟩ := e
      obtain ⟨fb, rb, -⟩ := h b w he
      simp only [Function.comp, entryKey]
      exact decide_eq_decide.mpr (hk _ _ _ _ fb fa rb ra)
    simp only [mget, clsVal, hcls, List.head?_map]
    cases (keyCls (canonD a) es).head? <;> rfl
  have hval : ∀ a, Rw (ub (mget es d a)) (mget es d a) := fun a => by
    rcases mget_mem es d a with he | ⟨b, hb, -⟩
    · rw [he]; exact hd
    · exact (h _ _ hb).2.2
  refine ⟨hd, fun a ha _ => ?_, fun a' ha => ?_, fun a' b' hm => ⟨_, (h _ _ hm).2.2⟩⟩
  · obtain ⟨w, hm⟩ := entryKeys_mem ha
    obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp hm
    cases he
    obtain ⟨fa, ra, -⟩ := h _ _ hab
    exact ⟨a0, ra, by
      show Rw (mget _ _ (ua a0)) (mget es d a0)
      rw [key fa ra]; exact hval a0⟩
  · obtain ⟨w, hm⟩ := entryKeys_mem ha
    obtain ⟨fa, ra, -⟩ := h _ _ hm
    exact ⟨_, fa, ra, by rw [key fa ra]; exact hval a'⟩

section
variable {O : Oracle} {P PW : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {τ τs : List (Id × Id)} {ds : Insts} {E : Id → Bool} {dk : Id → List Ty → Bool} {M : List (Ty × Id)}
  {n : Nat}

mutual
/-- **Every value of the type of an element of the query is what a value of the kind of the element
is lowered to.** -/
theorem ek_up (hO : O.Sound) (hTW : O.TypingWF PW) (hD : DataUp O P K C CT τ τs ds dk M n)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → foK E e = true) :
    ∀ {A : Ty} {k : LK}, ekOf τ ds A = some k → upTy τs dk A = true → ∀ {env : Env} {w : Value},
      sizeOf w < n → O.has_type P env w (lowTy τs M A) = true → ∃ x, FoV x ∧ VK K C k x w CT
  | .IntegerType, _, h, _, env, w, hsz, hw | .BooleanType, _, h, _, env, w, hsz, hw
  | .RealType, _, h, _, env, w, hsz, hw | .StringType, _, h, _, env, w, hsz, hw => by
    cases h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    refine ⟨w, ?_⟩
    cases w <;> simp at hw
    exact ⟨.prim rfl, by simp [VK]⟩
  | .CharType, _, h, _, env, w, hsz, hw => by
    cases h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    cases w <;> simp at hw
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
    exact ⟨.CharV _, .prim rfl, _, rfl, rfl⟩
  | .UnitType, _, h, _, env, w, hsz, hw => by
    cases h
    simp only [lowTy] at hw
    obtain ⟨vs, rfl, hv⟩ := (has_type_tuple hO hTW).mp hw
    cases hv
    exact ⟨.UnitV, .prim rfl, rfl, rfl⟩
  | .RoundingModeType, _, _, h, _, _, _, _ => by simp [upTy] at h
  | .BVType s n, _, h, _, env, w, hsz, hw => by
    simp only [ekOf] at h
    split at h <;> cases h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    cases w <;> simp at hw
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
    cases s
    · exact ⟨_, .prim rfl, ⟨_, rfl⟩, rfl⟩
    · exact ⟨.BVV true _ _, .prim rfl, _, rfl, rfl⟩
  | .FPType e s, _, h, _, env, w, hsz, hw => by
    simp only [ekOf] at h
    split at h <;> cases h
    simp only [lowTy] at hw
    rw [(hTW.so hO).has_type] at hw <;> try twf
    cases w <;> simp at hw
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hw
    exact ⟨.FPV e s _, .prim rfl, _, rfl, rfl⟩
  | .TypeParameter a, _, h, hu, env, w, hsz, hw => by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hu
    simp only [lowTy, hs] at hw
    obtain ⟨i, tps, rfl⟩ := hD.wrap a c s hc hs env w hw
    exact ⟨.GenericV a i, .prim rfl, i, tps, rfl, rfl⟩
  | .ADTType s Us, _, h, hu, env, w, hsz, hw =>
    hD.data s Us _ h (by simpa only [upTy] using hu) env w hsz (by simpa only [lowTy] using hw)
  | .RefinementType _ T _, _, h, hu, env, w, hsz, hw =>
    ek_up hO hTW hD hK hE hdE (A := T) (by simpa only [ekOf] using h) (by simpa only [upTy] using hu)
      hsz (by simpa only [lowTy] using hw)
  | .TupleType Ts, _, h, hu, env, w, hsz, hw => by
    obtain ⟨ks, hks, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw
    obtain ⟨ws, rfl, hv⟩ := (has_type_tuple hO hTW).mp hw
    obtain ⟨xs, h1, h2⟩ := eks_up hO hTW hD hK hE hdE hks (by simpa only [upTy] using hu) (fun x hx => by
      have := List.sizeOf_lt_of_mem hx
      simp only [Value.TupleV.sizeOf_spec] at hsz
      omega) hv
    exact ⟨.TupleV xs, .tuple h1, by simpa only [VK] using h2⟩
  | .SetType A, _, h, hu, env, w, hsz, hw => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [lowTy] at hw
    obtain ⟨b, ws, rfl, -, hv, -⟩ := (has_type_set hO hTW).mp hw
    obtain ⟨xs, hxs⟩ := exists_preimages (R := fun x w => VK K C k x w CT) fun w hw =>
      ek_up hO hTW hD hK hE hdE hk (by simpa only [upTy] using hu) (by
        have := List.sizeOf_lt_of_mem hw
        simp only [Value.SetV.sizeOf_spec] at hsz
        omega) (hv w hw)
    refine ⟨.SetV b xs, .set (foV_of_forall₂ hxs), ?_⟩
    simp only [VK]
    exact pm_of_forall₂ (hxs.imp fun _ _ h => h.2)
  | .MapType A B, _, h, hu, env, w, hsz, hw => by
    simp only [ekOf] at h
    split at h
    case h_2 => cases h
    case h_1 k v hk hv =>
    cases h
    simp only [upTy, Bool.and_eq_true] at hu
    simp only [lowTy] at hw
    obtain ⟨kt, vt, es, d, rfl, -, -, hd, hes, -⟩ := (has_type_map hO hTW).mp hw
    simp only [Value.MapV.sizeOf_spec] at hsz
    have hs := fun a b (h : MapEntry.MapEntry a b ∈ es) => sizeOf_entries h
    simp only [entKey, entVal] at hs
    classical
    have hA := fun a b hm => ek_up hO hTW hD hK hE hdE hk hu.1 (by have := hs a b hm; omega) (hes a b hm).1
    have hB := fun a b hm => ek_up hO hTW hD hK hE hdE hv hu.2 (by have := hs a b hm; omega) (hes a b hm).2
    have hd' := ek_up hO hTW hD hK hE hdE hv hu.2 (by omega) hd
    let ua : Value → Value := fun a => if h : ∃ x, FoV x ∧ VK K C k x a CT then h.choose else a
    let ub : Value → Value := fun a => if h : ∃ x, FoV x ∧ VK K C v x a CT then h.choose else a
    have ha : ∀ a, (∃ x, FoV x ∧ VK K C k x a CT) → FoV (ua a) ∧ VK K C k (ua a) a CT :=
      fun a h => by simp only [ua, dite_eq_left h]; exact h.choose_spec
    have hb : ∀ a, (∃ x, FoV x ∧ VK K C v x a CT) → FoV (ub a) ∧ VK K C v (ub a) a CT :=
      fun a h => by simp only [ub, dite_eq_left h]; exact h.choose_spec
    refine ⟨.MapV kt vt (es.map fun e => .MapEntry (ua (entryKey e)) (ub (entryVal e))) (ub d),
      .map (hb d hd').1 (fun a b hm => ?_) (fun a b hm => ?_), ?_⟩
    · obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp hm
      cases he; exact (ha a0 (hA _ _ hab)).1
    · obtain ⟨⟨a0, b0⟩, hab, he⟩ := List.mem_map.mp hm
      cases he; exact (hb b0 (hB _ _ hab)).1
    · simp only [VK]
      exact lookRel_unmap (vk_keepsD hK hE (ekOf_foK hdE hk))
        (fun a b hm => ⟨(ha a (hA _ _ hm)).1, (ha a (hA _ _ hm)).2, (hb b (hB _ _ hm)).2⟩)
        (hb d hd').2
  | .BagType _, _, h, _, _, _, _, _
  | .FunctionType _ _, _, h, _, _, _, _, _ | .PropType, _, h, _, _, _, _, _
  | .PiType _ _, _, h, _, _, _, _, _ | .SigmaType _ _, _, h, _, _, _, _, _ => by simp [ekOf] at h
/-- `ek_up` of each component. -/
theorem eks_up (hO : O.Sound) (hTW : O.TypingWF PW) (hD : DataUp O P K C CT τ τs ds dk M n)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : FoCtors E K.kinds)
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → foK E e = true) :
    ∀ {As : List Ty} {ks : List LK}, ekOfs τ ds As = some ks → upTys τs dk As = true →
      ∀ {env : Env} {ws : List Value},
      (∀ w ∈ ws, sizeOf w < n) → List.Forall₂ (fun w T => O.has_type P env w T = true) ws (lowTys τs M As) →
        ∃ xs, (∀ x ∈ xs, FoV x) ∧ VKs K C ks xs ws CT
  | [], _, h, _, env, ws, _, hw => by
    cases h
    simp only [lowTys] at hw
    cases hw
    exact ⟨[], by simp, by simp only [VKs]⟩
  | A :: As, _, h, hu, env, ws, hs, hw => by
    simp only [ekOfs] at h
    split at h
    · next k ks hk hks =>
      cases h
      simp only [upTys, Bool.and_eq_true] at hu
      simp only [lowTys] at hw
      cases hw with
      | cons h1 h2 =>
      obtain ⟨x, f1, r1⟩ := ek_up hO hTW hD hK hE hdE hk hu.1 (hs _ (.head _)) h1
      obtain ⟨xs, f2, r2⟩ := eks_up hO hTW hD hK hE hdE hks hu.2 (fun w h => hs w (.tail _ h)) h2
      refine ⟨x :: xs, fun y hy => ?_, by simp only [VKs]; exact ⟨r1, r2⟩⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact f1
      · exact f2 y hy
    · cases h
end

end

mutual
/-- The kinds of `ekOf` are kinds of elements, where the datatypes of `ds` are of `E`. -/
theorem ekOf_elK {τ : List (Id × Id)} {ds : Insts} {E : Id → Bool}
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true) :
    ∀ {A : Ty} {e : LK}, ekOf τ ds A = some e → elK E e = true
  | .IntegerType, _, h | .BooleanType, _, h | .RealType, _, h | .StringType, _, h
  | .CharType, _, h | .UnitType, _, h | .RoundingModeType, _, h => by cases h; rfl
  | .BVType s w, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    cases s <;> rfl
  | .FPType _ _, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    rfl
  | .TypeParameter _, _, h => by
    obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
  | .ADTType s Us, _, h => hdE s Us _ h
  | .RefinementType _ T _, _, h => ekOf_elK hdE (A := T) h
  | .TupleType Ts, _, h => by
    obtain ⟨ks, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [elK]; exact ekOfs_elKs hdE hk
  | .SetType A, _, h => by
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [elK]; exact ekOf_elK hdE (A := A) hk
  | .MapType A B, _, h => by
    simp only [ekOf] at h
    split at h <;> cases h
    next hk hw => simp only [elK, ekOf_elK hdE hk, ekOf_elK hdE hw, Bool.and_self]
  | .BagType _, _, h | .FunctionType _ _, _, h | .PropType, _, h
  | .PiType _ _, _, h | .SigmaType _ _, _, h => by simp [ekOf] at h
/-- `ekOf_elK` of each type. -/
theorem ekOfs_elKs {τ : List (Id × Id)} {ds : Insts} {E : Id → Bool}
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true) :
    ∀ {As : List Ty} {es : List LK}, ekOfs τ ds As = some es → elKs E es = true
  | [], _, h => by cases h; rfl
  | A :: As, _, h => by
    simp only [ekOfs] at h
    split at h <;> cases h
    next hk hks => simp only [elKs, ekOf_elK hdE hk, ekOfs_elKs hdE hks, Bool.and_self]
end

/-- A lookup of the key of an entry finds its value, where the keys have distinct normal forms. -/
theorem mget_of_nodup {a b d : Value} : ∀ {es : List MapEntry},
    ((map_keys es).map canonD).Nodup → MapEntry.MapEntry a b ∈ es → mget es d a = b
  | .MapEntry a' b' :: es, hn, hm => by
    simp only [map_keys, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.mp hm with he | hm
    · cases he; simp [mget, keyCls, clsVal, entryKey, entryVal]
    · have hne : canonD a' ≠ canonD a := fun h => hn.1 a (mem_keys.mpr ⟨b, hm⟩) h.symm
      have := mget_of_nodup (d := d) hn.2 hm
      simp only [mget, keyCls, List.filter_cons, entryKey, hne, decide_false, Bool.false_eq_true,
        ite_false] at this ⊢
      exact this

section
variable {O : Oracle} {P PW : Program} {K : CMap} {C : Codes} {CT : DCodes}
  {τ τs : List (Id × Id)} {ds : Insts} {E : Id → Bool} {dk : Id → List Ty → Bool} {M : List (Ty × Id)}
  {n : Nat}

/-- **The entries of a map of the type of an element have distinct keys, which are what values are
lowered to.** -/
theorem entries_ek (hO : O.Sound) (hTW : O.TypingWF PW) (hD : DataUp O P K C CT τ τs ds dk M n)
    (hK : ∀ c tps d tps' c', K c tps = some c' → K d tps' = some c' → c = d) (hE : ElCtors E K.kinds)
    (hdE : ∀ s Us e, ekOf τ ds (.ADTType s Us) = some e → elK E e = true)
    (hne : ∀ c, sort_equality P c = none) {A B : Ty} {k : LK} (hk : ekOf τ ds A = some k)
    (hu : upTy τs dk A = true) {env : Env} {kt vt : Ty} {es : List MapEntry} {d : Value}
    (hsz : sizeOf (Value.MapV kt vt es d) ≤ n)
    (hw : O.has_type P env (.MapV kt vt es d) (.MapType (lowTy τs M A) B) = true) :
    ∀ a b, MapEntry.MapEntry a b ∈ es → (∃ x, FoV x ∧ VK K C k x a CT) ∧ mget es d a = b := by
  obtain ⟨_, _, _, _, he, -, -, -, hes, fuel, hn⟩ := (has_type_map hO hTW).mp hw
  cases he
  have hA := fun a ha => let ⟨b, hm⟩ := mem_keys.mp ha
    ek_up hO hTW hD hK hE.fo (fun s Us e h => elK_foK (hdE s Us e h)) hk hu (by
      have := sizeOf_entries hm
      simp only [entKey, Value.MapV.sizeOf_spec] at this hsz
      omega) (hes a b hm).1
  have hel := ekOf_elK hdE hk
  classical
  rw [distinct_of_eq hO (κ := canonD)
    (fun a ha => by
      obtain ⟨x, -, r⟩ := hA a ha
      exact foV_noClo (vk_foV hE hel r))
    (fun a ha b hb => by
      obtain ⟨x, -, r⟩ := hA a ha
      obtain ⟨y, -, q⟩ := hA b hb
      exact (eqC2_low hO hK hE hne hel r q).1 fuel)] at hn
  simp only [Result.Ok.injEq, decide_eq_true_eq] at hn
  exact fun a b hm => ⟨hA a (mem_keys.mpr ⟨b, hm⟩), mget_of_nodup hn hm⟩

end

end Inox.Joined
