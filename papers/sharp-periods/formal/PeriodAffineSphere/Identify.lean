module

public import PeriodAffineSphere.Atlas
public import PeriodSchemePeriods.Input
public import PeriodFormalSmooth.SmoothPeriod

@[expose] public section

/-!
# Smooth affine pairs compute intrinsic scheme cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Schemes

namespace Single

variable {R : Type} [CommRing R] [Algebra ℂ R] {I : Ideal R}
  (A : Regions (fullCover R) (cut I))
  (K : Type) [CommRing K] [Algebra ℂ K] [Algebra K R] [IsScalarTower ℂ K R]
  [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]

/-- Any closed subscheme of the smooth affine ambient scheme
is allowed. The map includes the relative Čech cone. -/
def identify (k : ℕ) : (diagram I K).cochains.Cohomology k ≃ₗ[K] A.Cohomology (projection K) k :=
  FormalSmooth.identify (arrow A K) (closed_arrow A K) k

theorem pairing (S : AffineRings.Affine K) (E : AffineRings.Affine R)
    {k : ℕ} (z : (diagram I K).cochains.Cohomology k) :
    A.pairing (projection K) (actual A K S) (identify A K k z) = (atlas A K S E).pairing z := by
  rw [A.agrees]
  have he : A.restricted (projection K) (identify A K k z) = (arrow A K).induced k z :=
    FormalSmooth.projects (arrow A K) (closed_arrow A K) k z
  rw [he]
  exact realization A K S E z

end Single
end SharpPeriods.AlgSphere
