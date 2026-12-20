module

public import PeriodHodgeSystem.Symmetry
public import PeriodHodge.Metric
public import PeriodHodge.Grading
public import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Positive trace pairing for the Hodge metric
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}



variable {H A B : Mat r}

open scoped MatrixOrder in
theorem definite (h : Adjoint H A B) (hh : H.PosDef) (v : (A * B).trace.re=0) : A=0 := by
  obtain ⟨U,hu,he⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hh.isStrictlyPositive
  change H=Uᴴ * U at he
  have hi := (isUnit_iff_isUnit_det _).mp hu
  have h₁ := mul_nonsing_inv U hi
  have h₂ := nonsing_inv_mul U hi
  let X := U * A * U⁻¹
  have e : Xᴴ * U=U * B := by
    unfold X
    rw [conjTranspose_mul,conjTranspose_mul,mul_assoc,mul_assoc,← he,show Aᴴ * H=H * B from h,
      he,mul_assoc,← mul_assoc,← conjTranspose_mul,h₁,conjTranspose_one,one_mul]
  have t : (Xᴴ * X).trace=(A * B).trace := by
    rw [trace_mul_comm Xᴴ,show X * Xᴴ=U * (A * U⁻¹ * Xᴴ) by simp only [X,mul_assoc],trace_mul_comm U,
      mul_assoc,e,mul_assoc A,← mul_assoc U⁻¹,h₂,one_mul]
  have q := (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).2
  have w : X=0 := trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext (by rwa [t]) q)
  apply hu.mul_left_cancel
  have f := congrArg (fun Z => Z * U) w
  simpa only [X,mul_assoc,h₂,mul_one,zero_mul,mul_zero] using f

theorem cyclic (A B C : Mat r) : (bracket A B * C).trace=(A * bracket B C).trace := by
  simp only [bracket,sub_mul,mul_sub,trace_sub,← mul_assoc]
  rw [trace_mul_cycle A C]

theorem jacobi (A B C : Mat r) :
    bracket A (bracket B C)=bracket (bracket A B) C+bracket B (bracket A C) := by
  unfold bracket
  noncomm_ring


end SharpPeriods.SchmidSplit
