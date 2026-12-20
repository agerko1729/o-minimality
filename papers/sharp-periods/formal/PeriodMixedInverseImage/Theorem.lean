module

public import PeriodMixedInverseImage.BaseChange
public import PeriodTransverseSpecialization.Theorem

@[expose] public section

/-!
# Categorical inverse images, mixed structures and specialization
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

open scoped AlgebraicGeometry Schemes
open TransverseSpecialization (Divisor ring)
structure Claims : Prop where
  specialization : TransverseSpecialization.Claims
  compare : ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom]
    (f : X ⟶ Y) (P : Pair Y) (Q : Pair X) (C : GeometricComparison.Compatible P Q f)
    (D : Image P) (E : Image Q),RegularSingular D.F → RegularSingular E.F → Comparison C D E
  global : ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom]
    (f : X ⟶ Y) (P : Pair Y) (Q : Pair X) (C : GeometricComparison.Compatible P Q f)
    (a b : ℤ),Comparison C (GeometricGlobal.image P a) (GeometricGlobal.image Q b)
  canonical : ∀ (X Y : Schemes.Space) [Smooth X.hom] [Smooth Y.hom]
    (P : Pair Y) (f : X ⟶ Y) [LocallyOfFiniteType (Schemes.pull P.p f).hom] [CompactSpace (Schemes.pull P.p f).left]
    (h : Stable P f) (a b : ℤ),Canonical P f h a b
  divisor : ∀ (Y : Schemes.Space) (V : Op Y) (S : Type) [CommRing S] [Algebra ℂ S]
    [Smooth (Schemes.affine S).hom] (p : Op.ring V →ₐ[ℂ] S) (g : Op.ring V),Divisor p g →
    letI : Algebra ℂ (Op.ring (FreeConnection.full S)) := (Op.chart (FreeConnection.full S)).algebra
    Divisor (ring (enter V p) (FreeConnection.full S) V (within V p)) g

theorem verified : Claims where
  specialization := TransverseSpecialization.verified
  compare _ _ _ _ _ _ _ := comparison
  global _ _ _ _ _ _ _ := global
  canonical _ _ _ _ P f _ _ := canonical P f
  divisor _ V _ _ _ _ p _ := divisor V p

end
end SharpPeriods.MixedInverseImage
