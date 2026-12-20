module

public import PeriodGeometricComparison.Dense

@[expose] public section

/-!
# Regular realizations of geometric direct images are arithmetic
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open AlgebraicBundle GeometricPeriods GeometricDirect RelativeBetti.Geometric
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (g : GaussManin)

def regular : Selection := fun F => RegularSingular F.F

theorem singular (h : Rational D.F) : RegularSingular D.F := by
  intro R L _ _ _ _ _ _ _ _ _ T p
  obtain ⟨M,q,hm,hf,ht⟩ := h R L T p
  exact ⟨M,hm,hf,ht.stable⟩

theorem at_infinity (h : WeylKatz.Bundle.Global D.F) : RegularSingular D.F :=
  singular D (IntegralTraits.rational _ h)

include g in
theorem regular_iff : RegularSingular D.F ↔ WeylKatz.Bundle.Global D.F :=
  ⟨global D g,at_infinity D⟩

include g in
theorem rational (hr : RegularSingular D.F) : Rational D.F :=
  IntegralTraits.rational _ (global D g hr)

include g in
theorem equal : @regular = @GeometricPeriods.arithmetic := by
  funext S h P D
  exact propext (regular_iff D g)

include g in
theorem admissible : GeometricPeriods.Admissible regular := fun _ _ _ D h => .inr (global D g h)

end SharpPeriods.GeometricComparison
