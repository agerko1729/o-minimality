module

public import PeriodGeometricLanguage.Filtration

@[expose] public section

/-!
# The geometric period language and its independence from the choice of a regular realization
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricLanguage

open GeometricPeriods SharpLN.LN SharpLN.Filtration Converse

structure Claims : Prop where
  choice : Choice canonical
  perverse : periods = PerversePeriods.periods
  independent : ∀ {R : Selection}, Choice R → GeometricScalar.language R = periods
  affine : Equivalent PerversePeriods.constructed
  global : ∀ d, Equivalent (GeometricGlobal.language d)
  scheme : ∀ J, Equivalent (LocalPeriods.LocalClass.Generated J)
  projective : ∀ J, Equivalent (Realized.Projective J)
  integrals : ∀ L, Included periods L ↔ Integrals L
  filtration : ∀ {L}, Equivalent L → ∀ B G, Common.Sharp L B G ↔ Common.Sharp periods B G
  sharp : LocalPeriods.LocalClass.Conclusion periods

theorem verified : Claims :=
  ⟨constructed,perverse,same,affine,global,scheme,projective,integrals,identical,estimates⟩

end SharpPeriods.GeometricLanguage
