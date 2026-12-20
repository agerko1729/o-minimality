module

public import PeriodRelativeBettiScalar.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

/-!
# Complexification and integral structure of rational relative singular cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory Set Module
open scoped TensorProduct

variable (P : TopPair.{0}) (k : ℕ)

def includeQ : cohom ℚ P k →ₗ[ℚ] Cohomology P k :=
  (embedding P k).comp (identify ℚ P k).toLinearMap

def compare : ℂ ⊗[ℚ] (cohom ℚ P k) →ₗ[ℂ] Cohomology P k := (includeQ P k).liftBaseChange ℂ

theorem compare_apply (c : ℂ) (v : cohom ℚ P k) (z : HZ P k) :
    compare P k (c ⊗ₜ[ℚ] v) (RelativeBetti.inc P k z) =
      c * ((evaluate ℚ P k v (inc ℚ P k z) : ℚ) : ℂ) := by
  rw [compare,LinearMap.liftBaseChange_tmul,LinearMap.smul_apply,smul_eq_mul]
  exact congrArg (c * ·) (eval P k (identify ℚ P k v) z)

theorem include_natural {Q : TopPair.{0}} (f : P ⟶ Q) (u : cohom ℚ Q k) :
    includeQ P k (HomologicalComplex.homologyMap ((cochainFunctor ℚ).map f.op) k u) =
      RelativeBetti.pull k f (includeQ Q k u) := by
  change embedding P k (identify ℚ P k _) = _
  rw [identify_natural,embedding_natural]
  rfl

variable [Module.Finite ℤ (HZ P k)]

theorem rational_span : Submodule.span ℚ (lattice P k) = (embedding P k).range := by
  refine le_antisymm (Submodule.span_le.mpr (contains P k)) ?_
  obtain ⟨r,A,B,h⟩ := basis P k
  rintro _ ⟨x,rfl⟩
  rw [← A.sum_repr x,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul,(h i).1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (h i).2)

theorem bijective : Function.Bijective (compare P k) := by
  obtain ⟨r,A,B,h⟩ := basis P k
  let E := (A.map (identify ℚ P k).symm).baseChange ℂ
  let g := E.equiv B (Equiv.refl _)
  have he : compare P k = g.toLinearMap := by
    apply E.ext
    intro i
    change compare P k (E i) = E.equiv B (Equiv.refl _) (E i)
    rw [Basis.equiv_apply]
    change compare P k (Basis.baseChange ℂ _ i) = B i
    rw [Basis.baseChange_apply,compare,LinearMap.liftBaseChange_tmul,one_smul]
    change embedding P k (identify ℚ P k ((identify ℚ P k).symm (A i))) = B i
    rw [LinearEquiv.apply_symm_apply,(h i).1]
  rw [he]
  exact g.bijective

def comparison : ℂ ⊗[ℚ] (cohom ℚ P k) ≃ₗ[ℂ] cohom ℂ P k :=
  (LinearEquiv.ofBijective (compare P k) (bijective P k)).trans (identify ℂ P k).symm

theorem rational_finite : FiniteDimensional ℚ (cohom ℚ P k) := by
  obtain ⟨r,A,_,_⟩ := basis P k
  exact Module.Finite.of_basis (A.map (identify ℚ P k).symm)

end SharpPeriods.RelativeBetti.Scalar
