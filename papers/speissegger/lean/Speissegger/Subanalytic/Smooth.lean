module

public import Speissegger.Subanalytic.Scene
public import Speissegger.Subanalytic.Approx.Kernel
public import Speissegger.Singular.Basic

@[expose] public section

/-! # Converting a bounded affine presentation into a scalar chart -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Subanalytic.Phase
open Prepare

variable {α : Type} {U : Generic α} {f : Point α → ℝ}

theorem regular_coordinate (C : Approx.Coordinate (algebra U) last) :
    ∃ D : Terminal.State U, D.z =ᶠ[U.tested] C.z := by
  obtain ⟨b,hb,he⟩ := C.hb
  obtain ⟨r,hr,hk⟩ := C.hr
  have hn : ∀ᶠ t in U.base, r t ≠ 0 := by
    rcases hr.either with hz | hn
    · obtain ⟨x,hn,he,hh⟩ :=
        ((C.nz.and (hk.and (U.from_base.eventually hz))).filter_mono U.tested_le).exists
      exact (hn (he.trans hh)).elim
    exact hn
  refine ⟨⟨b,r,hb,hr,hn⟩,?_⟩
  filter_upwards [he,hk] with x he hk
  simp only [Terminal.State.z,Approx.Coordinate.z,last,he,hk,Function.comp_apply]

theorem regular_state (H : Approx.Represented (algebra U) last f) :
    ∃ (D : Terminal.State U) (v : ℝ), Tendsto D.z U.tested (𝓝 v) ∧ Family U D.z v f := by
  obtain ⟨A⟩ := H
  obtain ⟨D,hD⟩ := regular_coordinate A.D
  obtain ⟨g,hg,he⟩ := A.gain
  obtain ⟨b,hb,hk⟩ := lift_maps A.A.bounded A.A.limit
  let B : Kernel U A.D.y := ⟨A.A.E,b,A.A.q,hb,A.A.F,A.A.analytic⟩
  refine ⟨D,A.D.y,A.D.limit.congr' hD.symm,g,B,hg,?_⟩
  filter_upwards [A.identity,he,hk,hD] with x hx he hk hD
  simpa only [B,Kernel.eval,Approx.Kernel.eval,he,hk,Function.comp_apply,hD] using hx

theorem gap_state (A : Offset (algebra U) last) :
    ∃ D : Terminal.State U, A.w =ᶠ[U.tested] D.z := by
  obtain ⟨b,hb,he⟩ := A.hb
  have hn : A.sign ≠ 0 := by
    intro e
    have hh := A.sq
    simp [e] at hh
  let D : Terminal.State U :=
    ⟨b,fun _ => A.sign⁻¹,hb,Factor.const U _,.of_forall fun _ => inv_ne_zero hn⟩
  refine ⟨D,?_⟩
  filter_upwards [he] with x he
  simp only [Offset.w,last,he,Function.comp_apply,Terminal.State.z,D,div_inv_eq_mul,mul_comm]

end Speissegger.Subanalytic.Phase
