module

public import PeriodSpecializationTraits.Realize
public import PeriodSpecialization.Curve
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Testing a filtered differential module only on smooth algebraic curves
-/

namespace SharpPeriods.SpecializationTraits

open CurveTest

set_option autoImplicit false

noncomputable section

variable {K : Type} [CommRing K] [Algebra ℂ K] {n r : ℕ}
  (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K)

/-- It suffices to supply the filtered specialization for punctures
of smooth affine algebraic curves with an étale parameter. -/
def Extends : Prop :=
  ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
    [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
    (T : Trait ℂ R L) (A : Chart ℂ R T.t) (f : K →ₐ[ℂ] puncture T A),
      Specialization.Extension (T.pull u Y ((openMap T A).comp f).toRingHom)

theorem extends_all [Algebra.FiniteType ℂ K] (h : Extends u Y) : Specialization.Extends u Y := by
  intro R L _ _ _ _ _ _ _ _ _ T g
  obtain ⟨A,f,rfl⟩ := realize T g
  exact h R L T A f

theorem test [Algebra.FiniteType ℂ K] (h : Extends u Y) : CurveTest.Test u Y :=
  Specialization.test u Y (extends_all u Y h)

structure Claims : Prop where
  spreads :
    ∀ (k R L K : Type) [Field k] [IsAlgClosed k] [CharZero k]
      [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
      [Algebra k R] [Algebra k L] [Algebra R L] [IsScalarTower k R L] [IsFractionRing R L]
      [CommRing K] [Algebra k K] [Algebra.FiniteType k K]
      (T : Trait k R L) (g : K →ₐ[k] L),
      ∃ (A : Chart k R T.t) (f : K →ₐ[k] puncture T A), (openMap T A).comp f = g
  curves :
    ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] (n r : ℕ)
      (u : Fin n → K) (Y : Fin n → Matrix (Fin r) (Fin r) K),
      Extends u Y → CurveTest.Test u Y

theorem verified : Claims where
  spreads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T g := realize T g
  curves _ _ _ _ _ _ u Y h := test u Y h

end
end SharpPeriods.SpecializationTraits
