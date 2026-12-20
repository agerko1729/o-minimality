module

public import PeriodHodgeFlags.Plucker

@[expose] public section

/-!
# Normalized generators in affine Grassmannian coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeFlags

open Hodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n r : ℕ}
  (E : Module.Basis (Fin n) ℂ V) (b : Fin r → V)
variable (f : Fin r → Fin n)

def row (j : Fin n) := evaluate b (E.dualBasis j)
def normalize := (matrix E b f).det⁻¹ • (matrix E b f).cramer
def coeff (i : Fin r) (j : Fin n) := plucker E b (update f i j) / plucker E b f
def vector (i : Fin r) := E.equivFun.symm (coeff E b f i)

theorem component (i : Fin r) (j : Fin n) :
    row E b j i = E.equivFun (b i) j := Module.Basis.dualBasis_apply _ _ _

theorem compute (j : Fin n) : normalize E b f (row E b j) = row E (vector E b f) j := by
  funext i
  rw [component,vector,LinearEquiv.apply_symm_apply]
  simp only [normalize,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,coeff,plucker,row,matrix,
    HodgeWeights.cramer,div_eq_inv_mul]

variable (h : plucker E b f ≠ 0)
include h

theorem reverse (j : Fin n) : (matrix E b f).mulVec (row E (vector E b f) j) = row E b j := by
  rw [← compute,normalize,LinearMap.smul_apply,Matrix.mulVec_smul,Matrix.mulVec_cramer]
  exact inv_smul_smul₀ h _

theorem pivot_row (i j : Fin r) : coeff E b f i (f j) = (Pi.single j 1 : Vec r) i := by
  have e : row E (vector E b f) (f j) = Pi.single j 1 := by
    apply HodgeWeights.injective (evaluate b) E.dualBasis f h
    change (matrix E b f).mulVec _ = (matrix E b f).mulVec _
    rw [reverse E b f h,Matrix.mulVec_single_one]
    rfl
  have he := congrFun e i
  rwa [component,vector,LinearEquiv.apply_symm_apply] at he

end SharpPeriods.HodgeFlags
