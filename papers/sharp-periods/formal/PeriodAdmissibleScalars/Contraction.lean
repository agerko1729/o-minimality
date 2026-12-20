module

public import PeriodAdmissibleScalars.Expansion
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-!
# Contraction of a scalar extension by linear functionals on the field
-/

noncomputable section

namespace SharpPeriods.AdmissibleScalars

open Set Function AdmissibleWeights
open RelativeMonodromy (Relative)

variable {K V L Z : Type} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module L Z]
  {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
  {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}

open Module
open scoped BigOperators

variable [Algebra K L] [Module K Z] [IsScalarTower K L Z] {I : Type} [Fintype I]
  (b : Basis I K V) (d : Basis I L Z) (f : V →ₗ[K] Z)
  (same : ∀ i,f (b i)=d i)
variable (u : L →ₗ[K] K)

/-- Extract a scalar component. This is not in general linear over the
larger field. -/
def contract : Z →+ V where
  toFun z := ∑ i,u (d.repr z i) • b i
  map_zero' := by simp
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]

include same

theorem coefficients (x : V) (i : I) : d.repr (f x) i = algebraMap K L (b.repr x i) := by
  classical
  have h : f x = ∑ j, (algebraMap K L (b.repr x j)) • d j := by
    rw [show (∑ j, (algebraMap K L (b.repr x j)) • d j) = f (∑ j, b.repr x j • b j) from ?_,
      b.sum_repr]
    simp only [map_sum,map_smul,same,IsScalarTower.algebraMap_smul]
  rw [h]
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,Basis.repr_self_apply]
  simp

theorem elementary (a : L) (x : V) : contract b d u (a • f x) = u a • x := by
  change (∑ i, u (d.repr (a • f x) i) • b i) = _
  have h (i : I) : d.repr (a • f x) i = (b.repr x i) • a := by
    rw [map_smul,Finsupp.smul_apply,smul_eq_mul,coefficients b d f same,Algebra.smul_def,mul_comm]
  rw [show u a • x = u a • (∑ i,b.repr x i • b i) from congrArg _ (b.sum_repr x).symm,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h,map_smul,smul_eq_mul,smul_smul,mul_comm]

theorem component (x : V) : contract b d u (f x) = u 1 • x := by
  simpa only [one_smul] using elementary b d f same u 1 x


end SharpPeriods.AdmissibleScalars
