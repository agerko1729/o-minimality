module

public import PeriodHodge.Projections
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Passing Griffiths transversality to orthogonal projections
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

variable {r : ℕ} {P R : ℂ → Mat r} {z : ℂ}

theorem d_holomorphic (hf : DifferentiableAt ℂ R z) (v : ℂ) : D v R z = v • deriv R z := by
  rw [D, hf.fderiv_restrictScalars ℝ]
  change (fderiv ℂ R z) v = _
  conv_lhs => rw [← mul_one v, ← smul_eq_mul, map_smul]
  rfl

theorem holomorphic_db (hf : DifferentiableAt ℂ R z) : db R z = 0 := by
  simp only [db, W, d_holomorphic hf, one_smul, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]

theorem holomorphic_dz (hf : DifferentiableAt ℂ R z) : dz R z = deriv R z + deriv R z := by
  simp only [dz, W, d_holomorphic hf, one_smul, smul_smul, neg_mul, I_mul_I, neg_neg]

private theorem differentiate_image (hp : Smooth P z) (hr : DifferentiableAt ℂ R z)
    (h : ∀ᶠ w in 𝓝 z, SameImage (P w) (R w)) (s : ℂ) :
    W s P z * P z = (1 - P z) * W s R z * P z := by
  have e : (fun w => P w * R w) =ᶠ[𝓝 z] R := h.mono fun _ k => k.1
  have b := w_congr s e
  rw [w_mul _ hp.diff (hr.restrictScalars ℝ)] at b
  have c := congrArg (fun t : Mat r => t * P z) b
  rw [add_mul, mul_assoc (W s P z), h.self_of_nhds.2] at c
  rw [sub_mul, one_mul, sub_mul, eq_sub_iff_add_eq, add_comm]
  exact c

theorem holomorphic_image (hp : Smooth P z) (hr : DifferentiableAt ℂ R z)
    (h : ∀ᶠ w in 𝓝 z, SameImage (P w) (R w)) : db P z * P z = 0 := by
  have e := differentiate_image hp hr h I
  change db P z * P z = (1 - P z) * db R z * P z at e
  rwa [holomorphic_db hr, mul_zero, zero_mul] at e

theorem transverse_image (hp : Smooth P z) (hr : DifferentiableAt ℂ R z)
    (h : ∀ᶠ w in 𝓝 z, SameImage (P w) (R w)) {A : Mat r}
    (hn : A * P z = P z) (ht : A * (deriv R z * P z) = deriv R z * P z) :
    A * (dz P z * P z) = dz P z * P z := by
  have e := differentiate_image hp hr h (-I)
  change dz P z * P z = (1 - P z) * dz R z * P z at e
  rw [e, holomorphic_dz hr, mul_assoc, add_mul, sub_mul, one_mul, mul_sub, ← mul_assoc A (P z), hn,
    mul_add, ht]

end SharpPeriods.Hodge
