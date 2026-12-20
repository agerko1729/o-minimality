module

public import PeriodGeometricProducts.Choice
public import PeriodGeometricProducts.Partition

@[expose] public section

/-!
# Theorem 1.1 on smooth affine absolute families and on all locally products pairs
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open GeometricPeriods RelativeBetti.Geometric SharpLN.LN SharpLN.Filtration Converse

/-- Restrict the canonical generators to locally products pairs. -/
def products : Selection := fun {_ _ P} D => GeometricLanguage.canonical D ∧ P.space.Trivializes

theorem products_sufficient : Sufficient products :=
  ⟨fun h => GeometricLanguage.constructed.regular h.1,fun h => ⟨_,h.1,h.2.2.2⟩⟩

structure Conclusion (L : Assignment) : Prop where
  same : GeometricLanguage.Equivalent L
  costs : ∀ B G, Common.Sharp L B G ↔ Common.Sharp GeometricLanguage.periods B G
  sharp : LocalPeriods.LocalClass.Conclusion L

theorem Sufficient.conclusion {R : Selection} (h : Sufficient R) : Conclusion (GeometricScalar.language R) :=
  ⟨h.equivalent,GeometricLanguage.verified.filtration h.equivalent,h.sharp⟩

structure Claims : Prop where
  strata : ∀ {S : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    {ι : Type} [Fintype ι] {X Y : ι → Schemes.Space} [∀ j, LocallyOfFiniteType (X j).hom]
    (p : ∀ j, X j ⟶ S) (i : ∀ j, Y j ⟶ X j) [∀ j, IsAffineHom (p j).left] [∀ j, IsClosedImmersion (i j).left],
    ∃ D : Partition S univ, ∀ T ∈ D.pieces, Products p i T
  sphere : Sphere.Contains periods
  smooth : Conclusion periods
  locallyTrivial : Conclusion (GeometricScalar.language products)
  choice : ∀ {R : Selection}, Sufficient R → Conclusion (GeometricScalar.language R)

theorem verified : Claims where
  strata := @partition
  sphere := spheres
  smooth := sufficient.conclusion
  locallyTrivial := products_sufficient.conclusion
  choice := Sufficient.conclusion

end SharpPeriods.GeometricProducts
