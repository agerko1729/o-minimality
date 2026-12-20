module

public import PeriodHodge.Pure
public import PeriodHodgeSystem.Quotients

@[expose] public section

/-!
# Isometries preserve the orthogonal projections of an invariant flag
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

variable {r : ℕ} {A B T Q : Mat r}

def gram (Q : Mat r) (v w : Vec r) : ℂ := star v ⬝ᵥ Q *ᵥ w

theorem gram_ext (h : ∀ v w, gram A v w = gram B v w) : A = B := by
  ext i j
  simpa only [gram, Pi.star_single, star_one, mulVec_single_one, single_dotProduct, one_mul, col_apply]
    using h (Pi.single i 1) (Pi.single j 1)

theorem gram_conj (A T : Mat r) (v w : Vec r) :
    gram (Tᴴ * A * T) v w = gram A (T *ᵥ v) (T *ᵥ w) := by
  rw [gram, gram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

theorem matrix_ext (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  mulVec_injective (funext h)

/-- A linear transformation with image fixed pointwise by the projection. -/
theorem fixed_matrix (h : ∀ v, A *ᵥ (B *ᵥ v) = B *ᵥ v) : A * B = B :=
  matrix_ext fun v => by rw [← mulVec_mulVec]; exact h v

/-- An isometry identifying the images of two orthogonal projections
intertwines the projections, even for an indefinite polarization. -/
theorem intertwine (hq : IsUnit Q) (ht : Tᴴ * Q * T = Q)
    (ha : Adjoint Q A A) (hb : Adjoint Q B B) (ea : A * A = A) (eb : B * B = B)
    (h : ∀ v, A *ᵥ v = v ↔ B *ᵥ (T *ᵥ v) = T *ᵥ v) : T * A = B * T := by
  have hu : IsUnit T := isUnit_of_mul_isUnit_right (ht.symm ▸ hq)
  have hd := (isUnit_iff_isUnit_det _).mp hu
  have h₁ := mul_nonsing_inv T hd
  have h₂ := nonsing_inv_mul T hd
  have hs : Adjoint Q T⁻¹ T := by
    unfold Adjoint
    calc
      _ = T⁻¹ᴴ * (Tᴴ * Q * T) := by rw [ht]
      _ = Q * T := by rw [← mul_assoc, ← mul_assoc, ← conjTranspose_mul, h₁, conjTranspose_one, one_mul]
  have e₁ : B * (T * A) = T * A := by
    apply fixed_matrix
    intro v
    rw [← mulVec_mulVec]
    exact (h _).mp (by rw [mulVec_mulVec, ea])
  have e₂ : A * (T⁻¹ * B) = T⁻¹ * B := by
    apply fixed_matrix
    intro v
    apply (h _).mpr
    rw [mulVec_mulVec v, ← mul_assoc, h₁, one_mul, mulVec_mulVec, eb]
  have e := ha.mul (hs.mul hb)
  rw [e₂] at e
  have k := e.unique (hs.mul hb) hq
  rw [mul_assoc, e₁] at k
  exact k

theorem same_image_iff (ha : A * A = A) (hb : B * B = B)
    (h : ∀ v, A *ᵥ v = v ↔ B *ᵥ v = v) : SameImage A B :=
  ⟨fixed_matrix fun v => (h _).mpr (by rw [mulVec_mulVec, hb]),
    fixed_matrix fun v => (h _).mp (by rw [mulVec_mulVec, ha])⟩

end SharpPeriods.Hodge
