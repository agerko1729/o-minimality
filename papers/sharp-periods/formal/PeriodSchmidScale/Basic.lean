module

public import PeriodSchmidOrbit.Theorem

@[expose] public section

/-!
# Monodromy weights, anisotropic dilation and the form on the associated graded
-/

noncomputable section

namespace SharpPeriods.SchmidScale

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


def dilation : Mat r := diagonal fun i => ((t^d i:ℝ):ℂ)
def dualForm : Mat r := fun i j => if d i+d j=0 then Q i j else 0
def degree : Mat r := diagonal fun i => (d i:ℂ)
def initial : Mat r := fun i j => if d i+2=d j then N i j else 0

theorem dilation_star : (dilation d t)ᴴ=dilation d t := by
  simp [dilation,diagonal_conjTranspose,Pi.star_apply]

theorem dilation_mul (u : ℝ) : dilation d t * dilation d u=dilation d (t*u) := by
  rw [dilation,dilation,diagonal_mul_diagonal,dilation]
  congr 1
  funext i
  simp [mul_zpow]

theorem dilation_one : dilation d 1=1 := by simp [dilation]

theorem dilation_inv (h : t≠0) : dilation d t * dilation d t⁻¹=1 := by
  rw [dilation_mul,mul_inv_cancel₀ h,dilation_one]

theorem inv_dilation (h : t≠0) : dilation d t⁻¹ * dilation d t=1 := by
  rw [dilation_mul,inv_mul_cancel₀ h,dilation_one]


end SharpPeriods.SchmidScale
