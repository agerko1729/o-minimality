module

public import PeriodRelativeBettiScalar.Tensor
public import PeriodRelativeBettiScalar.Representatives
public import PeriodRelativeBettiScalar.Generator

@[expose] public section

/-!
# The natural rational structure on ordinary relative singular cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory Set
open scoped TensorProduct

structure Claims : Prop where
  evaluation : ∀ (P : TopPair.{0}) (k : ℕ) (v : cohom ℚ P k) (c : ℂ) (z : HZ P k),
    compare P k (c ⊗ₜ[ℚ] v) (RelativeBetti.inc P k z) =
      c * ((evaluate ℚ P k v (inc ℚ P k z) : ℚ) : ℂ)
  functorial : ∀ (P Q : TopPair.{0}) (k : ℕ) (f : P ⟶ Q) (v : cohom ℚ Q k),
    includeQ P k (HomologicalComplex.homologyMap ((cochainFunctor ℚ).map f.op) k v) =
      RelativeBetti.pull k f (includeQ Q k v)
  finite : ∀ (P : TopPair.{0}) (k : ℕ) [Module.Finite ℤ (HZ P k)],
    FiniteDimensional ℚ (cohom ℚ P k) ∧ Function.Bijective (compare P k) ∧
      Submodule.span ℚ (lattice P k) = (embedding P k).range
  integers : ∀ (P : TopPair.{0}) (k : ℕ) [Module.Finite ℤ (HZ P (k-1))] (v : cohom ℤ P k),
    embedding P k (fromIntegral P k v) = includeClass P k v ∧
      (fromIntegral P k v = 0 ↔ v ∈ Submodule.torsion ℤ (cohom ℤ P k))

theorem verified : Claims where
  evaluation P k v c z := compare_apply P k c v z
  functorial P _ k f v := include_natural P k f v
  finite P k _ := ⟨rational_finite P k,bijective P k,rational_span P k⟩
  integers P k _ v := ⟨factors P k v,torsion P k v⟩

end SharpPeriods.RelativeBetti.Scalar
