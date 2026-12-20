module

public import PeriodHodgeWeights.Quotients

@[expose] public section

/-!
# Selecting a minor of full rank
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open Matrix Hodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n r : ℕ}
  (a : V →ₗ[ℂ] Vec r) (E : Module.Basis (Fin n) ℂ V) (f : Fin r → Fin n)

def matrix : Matrix (Fin r) (Fin r) ℂ := fun i j => a (E (f j)) i

theorem pivot (h : Surjective a) : ∃ f : Fin r → Fin n,(matrix a E f).det ≠ 0 := by
  have hs : ⊤ ≤ Submodule.span ℂ (range (a ∘ E)) := by
    rw [range_comp,← Submodule.map_span,E.span_eq,Submodule.map_top,LinearMap.range_eq_top.mpr h]
  let B := Module.Basis.ofSpan hs
  let u := B.indexEquiv (Pi.basisFun ℂ (Fin r))
  have hv (i : Fin r) : ∃ j,a (E j) = (B.reindex u) i := by
    have ht : (B.reindex u) i ∈ range B := by rw [← B.range_reindex u]; exact mem_range_self _
    exact Module.Basis.ofSpan_subset hs ht
  choose f hf using hv
  refine ⟨f,isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp ?_)⟩
  apply Matrix.linearIndependent_col_iff_isUnit.mp
  rw [show (matrix a E f).col = B.reindex u from funext hf]
  exact (B.reindex u).linearIndependent

theorem injective (h : (matrix a E f).det ≠ 0) : Injective (matrix a E f).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))

theorem cramer (j : Fin n) (i : Fin r) :
    (matrix a E f).cramer (a (E j)) i = (matrix a E (update f i j)).det := by
  rw [Matrix.cramer_apply]
  congr 1
  ext k l
  rw [Matrix.updateCol_apply]
  by_cases h : l = i <;> simp [matrix,h]

end SharpPeriods.HodgeWeights
