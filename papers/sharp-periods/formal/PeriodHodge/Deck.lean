module

public import PeriodHodge.Pure
public import PeriodHodge.Borel

@[expose] public section

/-!
# Borel’s monodromy lemma for polarized complex filtrations
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

variable {r n : ℕ} {M : Mat r}

private theorem inv_circle (hu : IsUnit M) (h : CircleSpectrum M⁻¹) : CircleSpectrum M := by
  intro a ha
  obtain ⟨v, hv, hn⟩ := ha.exists_hasEigenvector
  have e : M *ᵥ v = a • v := Module.End.mem_eigenspace_iff.mp hv
  have h' := congrArg (fun w => M⁻¹ *ᵥ w) e
  rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hu), one_mulVec, mulVec_smul] at h'
  have ha : a ≠ 0 := fun he => hn (by rw [h', he, zero_smul])
  have k : M⁻¹ *ᵥ v = a⁻¹ • v := by nth_rw 2 [h']; rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  have he := h a⁻¹ (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr k, hn⟩)
  simpa only [norm_inv, inv_eq_one] using he

/-- Inverse-transport convention for the monodromy of the moving
filtration written in the flat frame. -/
theorem Pure.circle (F : Pure upper r n)
    (hq : Mᴴ * F.Q * M = F.Q)
    (ht : ∀ z ∈ upper, ∀ i ≤ n, M * F.P i (z + 1) = F.P i z * M) :
    CircleSpectrum M :=
  F.flag.grading.circle (fun z hz => F.flag.transfer hq (ht z hz))

/-- The same assertion with the direct convention for translation
of the period map. Nondegeneracy makes the isometry a unit. -/
theorem Pure.circle_forward (F : Pure upper r n)
    (hq : Mᴴ * F.Q * M = F.Q)
    (ht : ∀ z ∈ upper, ∀ i ≤ n, M * F.P i z = F.P i (z+1) * M) :
    CircleSpectrum M := by
  have hu : IsUnit M := isUnit_of_mul_isUnit_right (show IsUnit (Mᴴ * F.Q * M) by rw [hq]; exact F.unit)
  have hm := (isUnit_iff_isUnit_det _).mp hu
  have h := mul_nonsing_inv M hm
  apply inv_circle hu
  apply F.circle
  · calc
      M⁻¹ᴴ * F.Q * M⁻¹ = M⁻¹ᴴ * (Mᴴ * F.Q * M) * M⁻¹ := by rw [hq]
      _ = (M * M⁻¹)ᴴ * F.Q * (M * M⁻¹) := by rw [conjTranspose_mul]; simp only [mul_assoc]
      _ = F.Q := by rw [h, conjTranspose_one, one_mul, mul_one]
  · intro z hz i hi
    apply hu.mul_left_cancel
    rw [← mul_assoc, h, one_mul, ← mul_assoc, ht z hz i hi, mul_assoc, h, mul_one]

end SharpPeriods.Hodge
