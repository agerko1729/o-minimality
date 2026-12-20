module

public import PeriodGeometricProducts.Families

@[expose] public section

/-!
# Simultaneous product strata for affine morphisms and their closed subfamilies
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricProducts

open RelativeBetti.Geometric
open RelativeBetti.Perverse (Pure)
variable {S : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  {ι : Type} [Fintype ι] {X Y : ι → Schemes.Space} [∀ j, LocallyOfFiniteType (X j).hom]
  (p : ∀ j, X j ⟶ S) (i : ∀ j, Y j ⟶ X j) [∀ j, IsAffineHom (p j).left] [∀ j, IsClosedImmersion (i j).left]

def Products (T : Piece S) : Prop := Pure T ∧ ∀ j,
  Whole (p j) (i j) T.support ∧ (RelativeBetti.family (Schemes.pr₂ (p j) T.enter)
    (Schemes.pullMap (p j) T.enter (i j))).Trivializes

theorem partition : ∃ D : Partition S univ, ∀ T ∈ D.pieces, Products p i T := by
  have h := Selectable.many Finset.univ (fun j _ => selectable (p j) (i j))
  obtain ⟨D,hD⟩ := RelativeBetti.Perverse.partition ⊤ h
  refine ⟨D,fun T hT => ⟨(hD T hT).1,fun j => ?_⟩⟩
  have ht := (hD T hT).2 j (Finset.mem_univ j)
  exact ⟨ht,(ht.restricted _ _ T.enter).trivializes _ _⟩

end SharpPeriods.GeometricProducts
