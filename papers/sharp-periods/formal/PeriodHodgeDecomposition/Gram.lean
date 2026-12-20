module

public import PeriodHodgeDecomposition.Tail

@[expose] public section

/-!
# Gram matrix and conjugated Hodge projections
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n d : ℕ}

namespace Pure
variable (D : Pure V n)
variable (E : Vec d ≃ₗ[ℂ] V)

def matrix : Mat d := fun i j => D.Q (E (Pi.single i 1)) (E (Pi.single j 1))

theorem hermitian : (D.matrix E).IsHermitian := by
  ext i j
  exact D.herm _ _

theorem expansion (v : Vec d) : E v = ∑ i, v i • E (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul,← Pi.single_smul,smul_eq_mul,mul_one]

theorem gram_eq (v w : Vec d) : gram (D.matrix E) v w = D.Q (E v) (E w) := by
  rw [expansion E v,map_sum,LinearMap.sum_apply]
  simp only [gram,mulVec,dotProduct,Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
  congr 1
  rw [expansion E w,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

def coord := E.trans D.total.symm

theorem coord_back (v) : D.total (D.coord E v) = E v := D.total.apply_symm_apply (E v)

def project (j : ℕ) : Mat d :=
  LinearMap.toMatrix' ((D.coord E).symm.toLinearMap.comp ((D.mask j).comp (D.coord E).toLinearMap))

theorem act (j : ℕ) (v : Vec d) : D.coord E (D.project E j *ᵥ v) = D.mask j (D.coord E v) := by
  rw [project,LinearMap.toMatrix'_mulVec]
  exact (D.coord E).apply_symm_apply _

theorem project_space (j) (v) : D.project E j *ᵥ v = v ↔ E v ∈ D.tail j := by
  rw [← (D.coord E).injective.eq_iff,D.act,D.fixed,D.coord_back]

theorem adjoint (j : ℕ) : Adjoint (D.matrix E) (D.project E j) (D.project E j) := by
  apply gram_ext
  intro v w
  simp only [gram,← mulVec_mulVec]
  rw [dotProduct_mulVec,← star_mulVec]
  change gram _ _ _ = gram _ _ _
  rw [D.gram_eq,D.gram_eq]
  simp only [← D.coord_back E,D.act,D.adj]

end Pure

end SharpPeriods.Hodge.Decomposition
