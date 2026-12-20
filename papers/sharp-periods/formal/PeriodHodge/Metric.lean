module

public import PeriodGeometry.MatrixExp
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Trace inequalities in a varying Hermitian metric

Conjugate to the standard metric at a single point. There is no
regularity assumption on the orthonormalizing change of frame.
-/

noncomputable section

open Matrix SharpPeriods.Exponential
open scoped ComplexOrder MatrixOrder

namespace SharpPeriods.Hodge

variable {r : ℕ}

/-- The equation for an adjoint makes sense also for the
indefinite form defining the polarization. -/
def Adjoint (H X Y : Mat r) : Prop := Xᴴ * H = H * Y

namespace Adjoint

variable {H A B C E : Mat r}

theorem flip (h : Adjoint H A B) (hh : H.IsHermitian) : Adjoint H B A := by
  have e := congrArg conjTranspose h
  simpa only [Adjoint, conjTranspose_mul, conjTranspose_conjTranspose, hh.eq] using e.symm

theorem mul (h : Adjoint H A B) (k : Adjoint H C E) : Adjoint H (A*C) (E*B) := by
  unfold Adjoint at *
  rw [conjTranspose_mul, mul_assoc, h, ← mul_assoc, k, mul_assoc]

theorem add (h : Adjoint H A B) (k : Adjoint H C E) : Adjoint H (A+C) (B+E) := by
  unfold Adjoint at *
  rw [conjTranspose_add, add_mul, h, k, mul_add]

theorem sub (h : Adjoint H A B) (k : Adjoint H C E) : Adjoint H (A-C) (B-E) := by
  unfold Adjoint at *
  rw [conjTranspose_sub, sub_mul, h, k, mul_sub]

theorem smul (h : Adjoint H A B) (x : ℝ) : Adjoint H (x • A) (x • B) := by
  unfold Adjoint at *
  rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, h]

theorem nonneg (h : Adjoint H A B) (hh : H.PosDef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨U, hu, he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hh.isStrictlyPositive
  change H = Uᴴ * U at he
  have hi := (isUnit_iff_isUnit_det _).mp hu
  have h1 := mul_nonsing_inv U hi
  have h2 := nonsing_inv_mul U hi
  let X := U * A * U⁻¹
  have e : Xᴴ * U = U * B := by
    unfold X
    rw [conjTranspose_mul, conjTranspose_mul, mul_assoc, mul_assoc, ← he, show Aᴴ * H = H * B from h,
      he, mul_assoc, ← mul_assoc, ← conjTranspose_mul, h1, conjTranspose_one, one_mul]
  have h' : (X * Xᴴ).trace = (A * B).trace := by
    rw [show X * Xᴴ = U * (A * U⁻¹ * Xᴴ) by simp only [X, mul_assoc], trace_mul_comm U,
      mul_assoc, e, mul_assoc A, ← mul_assoc U⁻¹, h2, one_mul]
  rw [← h']
  exact (RCLike.nonneg_iff.mp (posSemidef_self_mul_conjTranspose X).trace_nonneg).1

theorem schwarz (h : Adjoint H A A) (k : Adjoint H B B) (hh : H.PosDef) :
    (A * B).trace.re ^ 2 ≤ (A * A).trace.re * (B * B).trace.re := by
  have hp (x : ℝ) : 0 ≤ (A*A).trace.re * (x*x) + (2 * (A*B).trace.re) * x + (B*B).trace.re := by
    have hx := ((h.smul x).add k).nonneg hh
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul, trace_mul_comm B A,
      Complex.add_re, Complex.smul_re, smul_eq_mul] at hx
    linarith only [hx]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

end Adjoint

end SharpPeriods.Hodge
