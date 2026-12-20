module

public import PeriodHodge.Flag
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Smoothness of the orthogonal projector onto a holomorphic subbundle
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

variable {r : ℕ} {z : ℂ} {P R : ℂ → Mat r} {Q : Mat r}

/-- Two projections with the same image. Their kernels may differ. -/
def SameImage (P R : Mat r) : Prop := P * R = R ∧ R * P = P

theorem unit_near (hs : ContinuousAt P z) (hu : IsUnit (P z)) : ∀ᶠ w in 𝓝 z, IsUnit (P w) := by
  have h : ContinuousAt (fun w => (P w).det) z :=
    (continuous_id.matrix_det.continuousAt.comp hs)
  have e := (isUnit_iff_isUnit_det _).mp hu
  filter_upwards [h.eventually_ne e.ne_zero] with t ht
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)

theorem analytic_inv {B : Mat r} (hb : IsUnit B) : AnalyticAt ℂ (fun X : Mat r => X⁻¹) B := by
  obtain ⟨u, rfl⟩ := hb
  simp only [nonsing_inv_eq_ringInverse]
  exact analyticAt_inverse u

theorem Smooth.inv (hs : Smooth P z) (hu : IsUnit (P z)) : Smooth (fun w => (P w)⁻¹) z :=
  ((analytic_inv hu).restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ hs

/-- A local holomorphic projector need not be orthogonal. For an
indefinite polarization, put together its columns on the image at
the center and its adjoint complement on the kernel there. This
matrix is the identity at the center. -/
theorem smooth_orthogonal (hq : IsUnit Q) (hr : Smooth R z)
    (hp : ∀ᶠ w in 𝓝 z, Adjoint Q (P w) (P w) ∧ SameImage (P w) (R w)) :
    Smooth P z := by
  let S := fun w => Q⁻¹ * (R w)ᴴ * Q
  have hs : Smooth S z := (contDiffAt_const.mul hr.star).mul contDiffAt_const
  have adj (w) : Adjoint Q (R w) (S w) := by
    unfold Adjoint S
    rw [← mul_assoc, ← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hq), one_mul]
  have he : ∀ᶠ w in 𝓝 z, P w * S w = P w ∧ S w * P w = S w := by
    filter_upwards [hp] with w hw
    have a := (adj w).mul hw.1
    have b := hw.1.mul (adj w)
    rw [hw.2.2] at a
    rw [hw.2.1] at b
    exact ⟨a.unique hw.1 hq, b.unique (adj w) hq⟩
  let B := fun w => R w * P z + (1 - S w) * (1 - P z)
  have hb : Smooth B z := (hr.mul contDiffAt_const).add ((contDiffAt_const.sub hs).mul contDiffAt_const)
  have e : B z = 1 := by
    dsimp only [B]
    rw [hp.self_of_nhds.2.2, sub_mul, one_mul, mul_sub, mul_one, he.self_of_nhds.2, sub_self,
      sub_zero, add_sub_cancel]
  have hu : IsUnit (B z) := e.symm ▸ isUnit_one
  have h : P =ᶠ[𝓝 z] fun w => (R w * P z) * (B w)⁻¹ := by
    filter_upwards [hp, he, unit_near hb.continuousAt hu] with w hw hew hu
    have k : P w * B w = R w * P z := by
      dsimp only [B]
      rw [mul_add, ← mul_assoc, hw.2.1, ← mul_assoc, mul_sub (P w), mul_one, hew.1, sub_self,
        zero_mul, add_zero]
    rw [← k, mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), mul_one]
  exact ((hr.mul contDiffAt_const).mul (hb.inv hu)).congr_of_eventuallyEq h

end SharpPeriods.Hodge
