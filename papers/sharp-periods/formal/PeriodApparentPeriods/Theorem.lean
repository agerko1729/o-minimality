module

public import PeriodApparentPeriods.Comparison

@[expose] public section

/-!
# Arithmetic affine extension from a comparison with relative cycles
-/

namespace SharpPeriods.ApparentPeriods

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
open GeometricDiagram (FlatCycles)
open SharpLN.LN
variable {S X : Schemes.Space} [Smooth S.hom] (P : Pair S)

open scoped AffineArithmetic
open FreeConnection
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B] [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B]
  (q : A) [IsLocalization.Away q B] {n m r : ℕ}
  (C : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin m))
  (F : FormalConnection.Flat B (Fin r → B)) (j : space A ⟶ S)

include C in
theorem lattice (e : Link P (Schemes.along (ApparentFrames.inclusion A B ≫ j)) (model D F))
    (hq : IsRegular q) (ha : WeylKatz.Bundle.Global (model D F)) : Nonempty (ApparentLattice.Extension F q) := by
  have ht := e.framed
  rw [Schemes.along_comp] at ht
  exact ApparentFrames.arithmetic q (AffineArithmetic.coordinates C) D F
    (ht.restrict (Schemes.continuous_along j)) hq ha

def Claims : Prop :=
  ∀ (S : Schemes.Space) [Smooth S.hom] (P : Pair S)
    (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B] [Algebra.Smooth ℂ B]
    (q : A) [IsLocalization.Away q B], IsRegular q → ∀ (n m r : ℕ)
    (_C : Coframe.Coordinates ℂ A (Fin n)) (D : Coframe.Coordinates ℂ B (Fin m))
    (F : FormalConnection.Flat B (Fin r → B)) (j : space A ⟶ S),
    Nonempty (Link P (Schemes.along (ApparentFrames.inclusion A B ≫ j)) (model D F)) →
    WeylKatz.Bundle.Global (model D F) → Nonempty (ApparentLattice.Extension F q)

theorem verified : Claims := by
  intro S _ P A B _ _ _ _ _ _ _ _ _ q _ hq n m r C D F j e ha
  exact lattice P q C D F j e.some hq ha

end
end SharpPeriods.ApparentPeriods
