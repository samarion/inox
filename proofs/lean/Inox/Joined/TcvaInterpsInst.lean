/- Copyright 2009-2026 EPFL, Lausanne -/
module

public import Inox.Joined.TcvaInterps
public import Inox.Joined.GTMono
import all Inox.Semantics

@[expose] public section

/-!
# Values of type-checked closures across interpretations, with tables that agree

`tcva_interps` asks that the second program accept the tables of instances that the first accepts. Where the bodies
of the interpretations of the second call more functions, it accepts a table that agrees with each of them on the
instances that they list (`InstAgree`), and the bodies of the closures type check alike in it (`tcE_mono`).
-/

namespace Inox.Joined

open Inox.Semantics

section
variable {fs : List FunDef} {cs : List Constructor} {ss : List ADTSort} {is is' : List Interpretation}
  {eq : FunctionEquality} {ft : FunctionTypes} {A A' : Ask}
  (hGT : ∀ GT, GTOk (.Program fs cs ss is eq ft) GT → ∃ GT', InstAgree GT GT' ∧ GTOk (.Program fs cs ss is' eq ft) GT')
  (hA : ∀ T v, A T v → A' T v)
include hGT hA

omit hA in
theorem eqEv_interps_inst {s : Id} {tps Fs : List Ty} (h : EqEv (.Program fs cs ss is eq ft) s tps Fs) :
    EqEv (.Program fs cs ss is' eq ft) s tps Fs :=
  ⟨h.1, let ⟨GT, hg, he⟩ := h.2; let ⟨_, hI, hg'⟩ := hGT GT hg; ⟨_, hg', eqOk_mono hI he⟩⟩

set_option linter.unusedSectionVars false

mutual
/-- `tcva_interps`, where each table of instances that the first program accepts agrees with one that the second
accepts (`InstAgree`), as a table extended with the instances that the second program's bodies call does. -/
theorem tcva_interps_inst :
    ∀ {T : Ty} {v : Value}, TCVA A (.Program fs cs ss is eq ft) T v →
      TCVA A' (.Program fs cs ss is' eq ft) T v
  | _, _, .base h => .base h
  | _, _, .tuple h => .tuple (tcvla_interps_inst h)
  | _, _, .adt (hA := h1) hF h heq hta =>
    .adt (hA := ⟨hA _ _ h1.out⟩) hF (tcvla_interps_inst h) (fun e => eqEv_interps_inst hGT (heq e)) hta
  | _, _, .prop Γ hfv hbd hval => .prop Γ hfv hbd fun x T a hx ha => tcva_interps_inst (hval x T a hx ha)
  | _, _, .set (hA := h1) h hok => .set (hA := ⟨hA _ _ h1.out⟩) (tcvea_interps_inst h) hok
  | _, _, .bag (hA := h1) h ht => .bag (hA := ⟨hA _ _ h1.out⟩) (tcvba_interps_inst h) ht
  | _, _, .map (hA := h1) h hd hok =>
    .map (hA := ⟨hA _ _ h1.out⟩) (tcvma_interps_inst h) (tcva_interps_inst hd) hok
  | _, _, .refine h => .refine (tcva_interps_inst h)
  | _, _, .clo (hA := _) GT hG σ Γ hb' hbd hval hag =>
    let ⟨_, hI, hG'⟩ := hGT GT hG
    .clo (hA := ⟨(‹Asked (CloAsk A _ _ _)›).out.imp (hA _ _) (hA _ _)⟩) _ hG' σ Γ (tcE_mono hI _ _ _ hb') hbd
      (fun x T a hx ha => tcva_interps_inst (hval x T a hx ha)) hag
theorem tcvla_interps_inst :
    ∀ {Ts : List Ty} {xs : List Value}, TCVLA A (.Program fs cs ss is eq ft) Ts xs →
      TCVLA A' (.Program fs cs ss is' eq ft) Ts xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_interps_inst h) (tcvla_interps_inst t)
theorem tcvea_interps_inst :
    ∀ {T : Ty} {xs : List Value}, TCVEA A (.Program fs cs ss is eq ft) T xs →
      TCVEA A' (.Program fs cs ss is' eq ft) T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_interps_inst h) (tcvea_interps_inst t)
theorem tcvba_interps_inst :
    ∀ {T : Ty} {xs : List BagEntry}, TCVBA A (.Program fs cs ss is eq ft) T xs →
      TCVBA A' (.Program fs cs ss is' eq ft) T xs
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (tcva_interps_inst h) (tcvba_interps_inst t)
theorem tcvma_interps_inst :
    ∀ {K V : Ty} {xs : List MapEntry}, TCVMA A (.Program fs cs ss is eq ft) K V xs →
      TCVMA A' (.Program fs cs ss is' eq ft) K V xs
  | _, _, _, .nil => .nil
  | _, _, _, .cons h hv t => .cons (tcva_interps_inst h) (tcva_interps_inst hv) (tcvma_interps_inst t)
end

end

end Inox.Joined
