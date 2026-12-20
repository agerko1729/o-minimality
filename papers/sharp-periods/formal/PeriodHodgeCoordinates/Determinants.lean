module

public import PeriodHodgeCoordinates.Poles

@[expose] public section

/-!
# Meromorphic interpolation in a family of nonsingular linear systems
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions
variable {m : ℕ} {M : ℂ → Matrix (Fin m) (Fin m) ℂ} {z : ℂ}

theorem determinant (h : ∀ i j,MeromorphicAt (fun t => M t i j) z) :
    MeromorphicAt (fun t => (M t).det) z := by
  simp only [Matrix.det_apply']
  exact MeromorphicAt.fun_sum fun σ _ => analyticAt_const.meromorphicAt.mul
    (MeromorphicAt.fun_prod fun i _ => h (σ i) i)

theorem solve {f u : ℂ → V m} (hM : ∀ i j,MeromorphicAt (fun t => M t i j) z)
    (hf : ∀ i,MeromorphicAt (fun t => f t i) z)
    (hu : ∀ᶠ y in 𝓝 z,(M y).det ≠ 0 ∧ (M y).mulVec (u y) = f y) (i : Fin m) :
    MeromorphicAt (fun y => u y i) z := by
  have hc : MeromorphicAt (fun y => ((M y).updateCol i (f y)).det) z := by
    apply determinant
    intro a b
    simp only [Matrix.updateCol_apply]
    split
    · exact hf a
    exact hM a b
  apply (hc.div (determinant hM)).congr
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds] with y h
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr ((M y).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h.1))
  have eq : (M y).cramer (f y) = (M y).det • u y := inj (by rw [Matrix.mulVec_cramer,Matrix.mulVec_smul,h.2])
  change ((M y).updateCol i (f y)).det / (M y).det = u y i
  rw [← Matrix.cramer_apply,eq,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ h.1]

end SharpPeriods.HodgeCoordinates
