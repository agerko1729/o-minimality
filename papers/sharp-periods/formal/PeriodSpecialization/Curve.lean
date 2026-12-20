module

public import PeriodSpecialization.Extension
public import PeriodCurveTest.Trait

@[expose] public section

/-!
# Rational specialization on curves, including places without an affine center
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function

set_option autoImplicit false

noncomputable section

open CurveTest

variable {K R L : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [Field L] [Algebra ℂ R] [Algebra ℂ L] [Algebra R L]
  [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : Trait ℂ R L) {r : ℕ} (B : Matrix (Fin r) (Fin r) L)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R L] in
theorem residual : Residual (T.euler B) := by
  intro c x
  obtain ⟨b,hb⟩ := T.regular c
  refine ⟨b,?_⟩
  change T.operator B (c • x) - c • T.operator B x = b • T.t • x
  rw [← IsScalarTower.algebraMap_smul L,T.product,hb,IsScalarTower.algebraMap_smul,
    IsScalarTower.algebraMap_smul,add_sub_cancel_right,mul_comm,mul_smul]

theorem trait (h : Extension (T.euler B)) : Nearby.Regular (T.euler B) :=
  h.regular (finite_rows T.prime r) (residual T B)

variable {n : ℕ} (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K)

/-- The comparison must use the algebraic pullback, even at places
where some parameter functions have poles. -/
def Extends : Prop :=
  ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
    (T : Trait ℂ R L) (f : K →ₐ[ℂ] L), Extension (T.pull u Y f.toRingHom)

theorem test (h : Extends u Y) : CurveTest.Test u Y :=
  fun R L _ _ _ _ _ _ _ _ _ T f => trait T _ (h R L T f)

end
end SharpPeriods.Specialization
