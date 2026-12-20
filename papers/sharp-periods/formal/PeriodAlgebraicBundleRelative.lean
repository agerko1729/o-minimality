module

public import PeriodAlgebraicBundleRelative.Standard

@[expose] public section

/-! # Intrinsic Gauss–Manin operators on Kähler forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleGM
def Claims := ∀ (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] (n : ℕ) (D : Coframe.Coordinates ℂ B (Fin n)),
  (∀ v,(π B R).f v = 0 → ∃ u, expand (ω R D) u = v) ∧
  (Algebra.FormallySmooth B R → Submersive R D) ∧
  (Algebra.FormallySmooth ℂ R → Submersive R D → Algebra.FormallySmooth B R) ∧
  (∀ h : Submersive R D, Framed (R := R) D → (family R D h).Regular)
theorem verified : Claims := by
  intro B R _ _ _ _ _ _ n D
  refine ⟨kernel R D,?_,?_,fun h e => Framed.regular h e⟩
  · intro h;exact smooth_submersive B R D
  intro h k;exact submersive_smooth R D k

end SharpPeriods.AlgebraicBundleRelative
