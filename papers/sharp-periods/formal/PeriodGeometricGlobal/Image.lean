module

public import PeriodGeometricComparison
public import PeriodGeometricGlue
public import PeriodGeometricAffine
public import PeriodAlgebraicBundleRestriction

@[expose] public section

/-!
# The algebraic Gauss–Manin bundle on a prescribed Betti stratum
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricGlobal

open GeometricPeriods AlgebraicBundle
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (d : ℤ)

/-- The comparison is on the entire given stratum. The shift can be
prescribed, in particular to be its complex dimension. -/
def image : Image P :=
  GeometricGlue.image P (GeometricAffine.neighborhoods P) d

theorem shift : (image P d).shift = d := rfl

theorem arithmetic : WeylKatz.Bundle.Global (image P d).F :=
  GeometricGlue.arithmetic P (GeometricAffine.neighborhoods P) d

theorem rational : Rational (image P d).F :=
  IntegralTraits.rational _ (arithmetic P d)

theorem regular : RegularSingular (image P d).F :=
  GeometricComparison.at_infinity _ (arithmetic P d)

theorem exists_regular : ∃ E : Image P, E.shift = d ∧ RegularSingular E.F ∧ Rational E.F :=
  ⟨image P d,shift P d,regular P d,rational P d⟩

/-- The unique isomorphism is linear for the left action of *all*
algebraic differential operators. In both directions it preserves
the pairing with the original relative homology classes. -/
theorem comparison (E : Image P) (h : RegularSingular E.F) :
    ∃! b : E.M ≅ (image P d).M, AlgebraicBundleRestriction.Matches (image P d) E b :=
  AlgebraicBundleRestriction.geometric _ _ (rational P d) h

theorem pull {X : Schemes.Space} [Smooth X.hom] {j : X ⟶ S} {Q : Pair X}
    (C : GeometricComparison.Compatible P Q j) (k : ℤ) {U : X.left.Opens} {V : S.left.Opens}
    (h : U ≤ j.left ⁻¹ᵁ V) (s : Γ((image P d).M,V)) :
    ∃! t : Γ((image Q k).M,U), AlgebraicBundleRestriction.PeriodsAgree C (image P d) (image Q k) s t :=
  AlgebraicBundleRestriction.periods C _ _ (rational Q k) (regular P d) h s

end SharpPeriods.GeometricGlobal
