/- Copyright (c) 2026 Alex Gerko. Adapted in part from Hilbert16.Interior
   (SceneState, SceneLog, SceneLogState, SceneLogTrack)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD. -/
module

public import Speissegger.Terminal.Realize

@[expose] public section

/-! # Affine states with an analytic moving centre and scale -/

noncomputable section
open Set Filter Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Terminal
open Projection Dulac Prepare

variable {α : Type} (U : Generic α)

structure State where
  b : RealAt α
  R : RealAt α
  hb : Factor U b
  hR : Factor U R
  nz : ∀ᶠ t in U.base, R t ≠ 0

namespace State

def initial : State U :=
  ⟨0,1,Factor.const U 0,Factor.const U 1,.of_forall fun _ => one_ne_zero⟩

variable {U} (D : State U)

def z (x : Point α) := (x.2.2-D.b (project x))/D.R (project x)

/-- Mathlib's real logarithm satisfies `Real.log |z| = Real.log z`. -/
def v (x : Point α) := Real.log (D.z x)

theorem traces : ∃ I : Ribbon U, Known (whereAt square (fun p x => x.1 ∈ I.area p))
    (fun p x => D.z (p,x)) ∧ ∀ p x, x ∈ I.area p → D.R (p,x) ≠ 0 := by
  obtain ⟨I,hI⟩ := D.hb.trace.pair D.hR.trace
  obtain ⟨J,hJ⟩ := U.ribbon D.nz
  let K := I.inter J
  have h := (Known.ident encoded).fst.interval K.area K.open' K.connected
  have ht := Known.ident h.yes
  have hw := ht.fst.compose hI (fun _ _ h => h.2.1)
  exact ⟨K,(ht.snd.sub hw.fst).div hw.snd,fun p x h => hJ p x h.2⟩

theorem track : Track U D.z := by
  obtain ⟨I,h,_⟩ := D.traces
  exact ⟨Patch.ribbon I,h⟩

theorem nonzero : ∀ᶠ x in U.tested, D.z x ≠ 0 := by
  apply D.track.lift_ne
  obtain ⟨I,hI,hs⟩ := D.traces
  have h := (Known.ident encoded).fst.interval I.area I.open' I.connected
  have he := h.nest (hI.eq (Known.const h.yes 0))
  have hh := U.graph he (fun p x => D.b (p,x)) (fun p x h => by
    have ht : (x.2-D.b (p,x.1))/D.R (p,x.1) = 0 := h.2
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right (hs _ _ h.1)))
  filter_upwards [hh,show ∀ᶠ (x : Point α) in U.filter, x.2.1 ∈ I.area x.1 from I.physical] with x h₁ h₂
  exact fun h => h₁ ⟨h₂,h⟩

theorem track_power (q : ℚ) : Track U (fun x => |D.z x|^(q:ℝ)) := by
  obtain ⟨I,hI⟩ := D.track
  exact ⟨I,hI.abs.rpow (fun _ _ _ => abs_nonneg _) q⟩

theorem power_exp (q : ℚ) : ∀ᶠ x in U.tested, |D.z x|^(q:ℝ) = Real.exp ((q:ℝ)*D.v x) := by
  filter_upwards [D.nonzero] with x hx
  rw [Real.rpow_def_of_pos (abs_pos.mpr hx),Real.log_abs,mul_comm]
  rfl

theorem track_exp (q : ℚ) : Track U (fun x => Real.exp ((q:ℝ)*D.v x)) :=
  (D.track_power q).congr (D.power_exp q)

theorem represent : Realized U D.z := by
  let f := fun w : (ℝ × ℝ) × Plane => (w.2.2 - w.1.1) * w.1.2
  have hf (x) : AnalyticAt ℝ f x :=
    ((analyticAt_snd.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_fst)).mul
      (analyticAt_snd.comp analyticAt_fst)
  have hc : Bridge.Formula univ f := (Bridge.Code.second.snd.sub Bridge.Code.first.fst).mul Bridge.Code.first.snd
  have hR := ((Factor.const U 1).div D.hR).represent
  refine (((D.hb.represent.pair hR).pair (Realized.plane U)).map hc hf).congr (.of_forall fun x => ?_)
  exact (mul_one_div ..)

theorem represent_log : Realized U D.v := by
  obtain ⟨e,he⟩ := D.track.sign (D.nonzero.filter_mono U.tested_le)
  have h := D.represent.map (v := fun u : ℝ => sign e*u) ((Bridge.Code.const _).mul .var)
    (fun _ => analyticAt_const.mul analyticAt_id)
  refine (h.log he).congr (.of_forall fun _ => ?_)
  cases e <;> simp [v,sign]

theorem differential : ∀ᶠ x in U.tested, Smooth D.z x ∧ ∀ W,
    speed D.z x W = (W.2 - W.1*(dx D.b (project x) + dx D.R (project x)*D.z x)) / D.R (project x) := by
  filter_upwards [U.from_base.eventually D.hb.hasDeriv,U.from_base.eventually D.hR.hasDeriv,
    U.from_base.eventually D.nz] with x hb hR hn
  change HasDerivAt (fun t => D.b (x.1,t)) (dx D.b (project x)) x.2.1 at hb
  change HasDerivAt (fun t => D.R (x.1,t)) (dx D.R (project x)) x.2.1 at hR
  have ha : Smooth D.z x := by
    unfold Smooth z
    simp only [div_eq_mul_inv]
    exact (differentiableAt_snd.sub (hb.differentiableAt.comp _ differentiableAt_fst)).mul
      ((hR.differentiableAt.comp x.2 differentiableAt_fst).inv hn)
  refine ⟨ha,fun W => speed_of_path ha ?_⟩
  have hd := path_deriv x.2 W
  have he := (congrArg Prod.fst (path_zero x.2 W)).symm
  have hy : HasDerivAt (fun t => (path x.2 W t).2) W.2 0 := hd.snd
  have hD := (hy.sub (hb.comp_of_eq _ hd.fst he)).div (hR.comp_of_eq _ hd.fst he)
    (show D.R (x.1,(path x.2 W 0).1) ≠ 0 by rw [path_zero]; exact hn)
  refine hD.congr_deriv ?_
  simp only [Pi.sub_apply,Function.comp_apply,path_zero,z,Scene.project] at hn ⊢
  field_simp
  ring

theorem log_deriv : ∀ᶠ x in U.tested, Smooth D.v x ∧
    ∀ W, speed D.v x W = speed D.z x W / D.z x := by
  filter_upwards [D.differential,D.nonzero] with x h hn
  refine ⟨h.1.log hn,fun W => ?_⟩
  exact (h.1.change (f := fun _ => Real.log) (Real.hasDerivAt_log hn)).trans (div_eq_inv_mul ..).symm

theorem cross (C : Clock U) : ∀ᶠ x in U.tested, transverse C.log D.z x := by
  filter_upwards [C.log_deriv,D.differential,U.from_base.eventually D.nz] with x hl hs hn
  refine ⟨(0,1),by simp [hl.2],?_⟩
  simp [hs.2,hn]

theorem log_cross (C : Clock U) : ∀ᶠ x in U.tested, transverse C.log D.v x := by
  filter_upwards [D.cross C,D.log_deriv,D.nonzero] with x h ht hn
  obtain ⟨W,hv,hz⟩ := h
  exact ⟨W,hv,by rw [ht.2]; exact div_ne_zero hz hn⟩

end State

structure Regular (S : Scalar.System) (U : Generic S.Index) : Prop where
  horizontal : Track U (fun x => (S.V x.1 x.2).1)
  nz : ∀ᶠ x in U.tested, (S.V x.1 x.2).1 ≠ 0

variable {S : Scalar.System} {U : Generic S.Index}

theorem Regular.frame (H : Regular S U) (D : State U) (C : Clock U) :
    ∃ b, Scalar.LocalFrame S U C.log D.z b ∧ Scalar.LocalFrame S U C.log D.v b := by
  let f := fun x : Point S.Index => (S.V x.1 x.2).1/C.offset (project x)
  have h : Track U f := H.horizontal.div C.expr_offset.trace.track
  have hn : ∀ᶠ x in U.tested, f x ≠ 0 :=
    (H.nz.and (U.from_base.eventually C.valid)).mono fun _ h => div_ne_zero h.1 h.2
  obtain ⟨b,hb⟩ := h.sign (hn.filter_mono U.tested_le)
  have hi : ∀ᶠ x in U.tested, 0 < speed C.log x (oriented b (S.V x.1) x.2) := by
    filter_upwards [C.log_deriv,hb] with x ht hb
    cases b <;> simpa [sign,f,oriented,ht.2,neg_div] using hb
  exact ⟨b,⟨C.represent_log,D.represent,H.nz,hi,D.cross C⟩,
    ⟨C.represent_log,D.represent_log,H.nz,hi,D.log_cross C⟩⟩

end Speissegger.Terminal
