module

public import PeriodSchemePeriods.Automatic
public import PeriodSchemePeriods.Natural
public import PeriodSchemes.Identification

@[expose] public section

/-!
# Compatibility of intrinsic values with algebraic base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

namespace Pulled

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y : Space} (p : X ⟶ affine K) (f : Y ⟶ X) (C : Cover X m) (u : K →ₐ[ℂ] L)

theorem canonical (s : Point (affine L)) :
    (morphism p f C u).onPair s = (Canonical.comparison p f (specMap u) s).hom := by
  apply pair_ext
  ext x
  rfl

theorem push (s : Point (affine L)) (k : ℕ) (c : betti (pr₂ p (specMap u)) (pullMap p (specMap u) f) s k) :
    (morphism p f C u).push s k c = rebase p f k (specMap u) s c := by
  rw [Canonical.rebase_eq,← canonical p f C u]
  rfl

variable [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ L] [Nontrivial K] [Nontrivial L]
  {C} (A : Regions C f) (B : Regions (cover p C u) (pullMap p (specMap u) f))
  (E : AffineRings.Layout (A.covering p).cochains) (F : AffineRings.Layout (B.covering (pr₂ p (specMap u))).cochains)
  {k : ℕ} (z : A.Cohomology p k)

/-- Pullback commutes with the period pairing through the
canonical isomorphism on the actual fibers. -/
theorem period (s : Point (affine L)) (c : betti (pr₂ p (specMap u)) (pullMap p (specMap u) f) s k) :
    B.period (pr₂ p (specMap u)) F ((morphism p f C u).change A B z) s c =
      A.period p E z (along (specMap u) s) (rebase p f k (specMap u) s c) := by
  rw [← push p f C u]
  exact ((morphism p f C u).periods A B E F z s c).symm

end Pulled
end SharpPeriods.Schemes
