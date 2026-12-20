module

public import PeriodHodgeWeights.Pivot

@[expose] public section

/-!
# Generating the kernel by elimination in a set of pivot columns
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open Matrix Hodge
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n r : ℕ}
  (a : V →ₗ[ℂ] Vec r) (E : Module.Basis (Fin n) ℂ V) (f : Fin r → Fin n)

abbrev Rest := {j : Fin n // j ∉ range f}

def lift : Vec r →ₗ[ℂ] V := ∑ i, (LinearMap.proj i).smulRight (E (f i))

theorem lift_eq (v : Vec r) : lift E f v = ∑ i,v i • E (f i) := by
  simp [lift]

theorem applied (v : Vec r) : a (lift E f v) = matrix a E f *ᵥ v := by
  rw [lift_eq,map_sum]
  funext j
  simp [Matrix.mulVec,dotProduct,matrix,mul_comm]

def project : Module.End ℂ V :=
  let A := matrix a E f
  LinearMap.id - (lift E f).comp ((A.det⁻¹ • A.cramer).comp a)

theorem project_eq (j : Fin n) : project a E f (E j) =
    E j - ∑ i, ((matrix a E f).det⁻¹ * (matrix a E (update f i j)).det) • E (f i) := by
  simp only [project,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,lift_eq,Pi.smul_apply,smul_eq_mul,cramer]

variable (h : (matrix a E f).det ≠ 0)
include h

theorem image : (project a E f).range = a.ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    change a (v - lift E f ((matrix a E f).det⁻¹ • (matrix a E f).cramer (a v))) = 0
    rw [map_sub,applied,Matrix.mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ h,sub_self]
  intro v hv
  refine ⟨v,?_⟩
  change a v = 0 at hv
  simp [project,hv]

theorem vanishes (i : Fin r) : project a E f (E (f i)) = 0 := by
  let A := matrix a E f
  have he : A.det⁻¹ • A.cramer (a (E (f i))) = Pi.single i 1 := by
    apply injective a E f h
    rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,inv_smul_smul₀ h,Matrix.mulVec_single_one]
    rfl
  change E (f i) - lift E f (A.det⁻¹ • A.cramer (a (E (f i)))) = 0
  rw [he,lift_eq]
  simp [Pi.single_apply]

theorem kernel : a.ker = Submodule.span ℂ (range fun j : Rest f => project a E f (E j)) := by
  rw [← image a E f h,← Submodule.map_top,← E.span_eq,Submodule.map_span,← range_comp]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨j,rfl⟩
    by_cases hj : j ∈ range f
    · obtain ⟨i,rfl⟩ := hj
      rw [Function.comp_apply,vanishes a E f h]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨j.val,rfl⟩

end SharpPeriods.HodgeWeights
