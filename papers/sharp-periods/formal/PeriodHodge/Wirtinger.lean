module

public import PeriodHodge.Plane
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Wirtinger derivatives

The operators used here are twice the conventional derivatives.
In this normalization their product is the real Laplacian.
-/

noncomputable section

open Complex Filter
open scoped Topology

namespace SharpPeriods.Hodge

section Space

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] {f g : ℂ → V} {z : ℂ}

def W (s : ℂ) (f : ℂ → V) (z : ℂ) := D 1 f z + s • D I f z

abbrev dz := W (V := V) (-I)

abbrev db := W (V := V) I

theorem Smooth.w (h : Smooth f z) (s : ℂ) : Smooth (W s f) z :=
  (h.d 1).add ((h.d I).const_smul s)

omit [IsScalarTower ℝ ℂ V] in
theorem w_congr (s : ℂ) (h : f =ᶠ[𝓝 z] g) : W s f z = W s g z := by
  simp only [W, d_congr _ h]

omit [IsScalarTower ℝ ℂ V] in
theorem w_const (s : ℂ) (c : V) (z : ℂ) : W s (fun _ => c) z = 0 := by
  simp [W, d_const]

omit [IsScalarTower ℝ ℂ V] in
theorem w_neg (s : ℂ) (f : ℂ → V) (z : ℂ) : W s (fun w => -f w) z = -W s f z := by
  simp only [W, d_neg, smul_neg, neg_add]

omit [IsScalarTower ℝ ℂ V] in
theorem w_sub (s : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    W s (fun w => f w - g w) z = W s f z - W s g z := by
  simp only [W, d_sub _ hf hg, smul_sub]
  abel

theorem d_smul (v s : ℂ) (hf : DifferentiableAt ℝ f z) :
    D v (fun w => s • f w) z = s • D v f z := by
  change fderiv ℝ (s • f) z v = _
  rw [fderiv_const_smul hf s]
  rfl

theorem w_smul (s t : ℂ) (hf : DifferentiableAt ℝ f z) :
    W s (fun w => t • f w) z = t • W s f z := by
  simp only [W, d_smul _ _ hf, smul_add, smul_smul, mul_comm s t]

private theorem d_w (v s : ℂ) (hf : Smooth f z) :
    D v (W s f) z = D v (D 1 f) z + s • D v (D I f) z := by
  unfold W
  rw [d_add v (hf.d 1).diff (Smooth.diff ((hf.d I).const_smul s)), d_smul v s (hf.d I).diff]

theorem w_comm (s t : ℂ) (hf : Smooth f z) : W s (W t f) z = W t (W s f) z := by
  change D 1 (W t f) z + s • D I (W t f) z = D 1 (W s f) z + t • D I (W s f) z
  simp only [d_w _ _ hf, smul_add, smul_smul, mul_comm s t, dd_comm I 1 hf]
  abel

theorem db_dz (hf : Smooth f z) : db (dz f) z = lap f z := by
  change D 1 (W (-I) f) z + I • D I (W (-I) f) z = _
  simp only [d_w _ _ hf, dd_comm I 1 hf, smul_add, smul_smul, mul_neg, I_mul_I,
    neg_neg, one_smul, lap]
  rw [neg_smul]
  abel

omit [IsScalarTower ℝ ℂ V] in
theorem dz_add_db (f : ℂ → V) (z : ℂ) : dz f z + db f z = D 1 f z + D 1 f z := by
  simp only [dz, db, W, neg_smul]
  abel

end Space

section Algebra

variable {V : Type*} [NormedRing V] [NormedAlgebra ℂ V]
  {f g : ℂ → V} {z : ℂ}

theorem w_mul (s : ℂ) (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    W s (fun w => f w * g w) z = f z * W s g z + W s f z * g z := by
  simp only [W, d_mul _ hf hg, smul_add, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
  abel

end Algebra

end SharpPeriods.Hodge
