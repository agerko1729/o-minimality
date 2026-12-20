module

public import PeriodGeometricComparison.Conclusion
public import PeriodGeometricDirect.Equation
public import PeriodGeometricDirect.Degrees

@[expose] public section

/-!
# Comparison of relative Gauss–Manin realizations on algebraic strata
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open GeometricPeriods GeometricDirect AlgebraicBundle
open scoped Schemes

/-- Existence for arbitrary pairs on a single finite partition, regularity
at infinity, unique comparison preserving the pairings, and independence
of the choice of a regular realization. -/
structure Claims : Prop where
  strata : ∀ {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X)
    [IsClosedImmersion i.left], GeometricDirect.All p i regular
  arithmetic : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P),
    RegularSingular D.F ↔ WeylKatz.Bundle.Global D.F
  rational : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P),
    RegularSingular D.F → Rational D.F
  comparison : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P),
    regular D → regular E → ∃! A : E.M ≅ D.M, IsComparison D E A
  mixed : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P),
    graded D → regular E → ∃! A : E.M ≅ D.M, IsComparison D E A
  sections : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P),
    regular D → regular E → ∀ {b v : ℕ} (U : Locus.Domain S b) (a : Reading P b v),
      D.Algebraic U a ↔ E.Algebraic U a
  choice : ∀ {C : Selection}, Choice C → GeometricPeriods.strata C = periods
  sphere : Sphere.Contains periods
  sharp : LocalPeriods.LocalClass.Conclusion periods

theorem verified : Claims where
  strata p i _ := by
    rw [equal gaussManin]
    exact GeometricDirect.all p i gaussManin
  arithmetic D := regular_iff D gaussManin
  rational D := rational D gaussManin
  comparison D E := compare gaussManin D E
  mixed D E h := mixed D E h.1 h.2
  sections D E hD hE _ _ _ _ := by
    obtain ⟨_,h,_⟩ := compare gaussManin E D hE hD
    exact h.equivalent
  choice := language gaussManin
  sphere := by
    rw [strata_eq gaussManin]
    exact GeometricSphere.Comparison.contains (GeometricDirect.spheres gaussManin)
  sharp := estimates gaussManin

end SharpPeriods.GeometricComparison
