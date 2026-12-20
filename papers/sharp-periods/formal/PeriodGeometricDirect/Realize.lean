module

public import PeriodGeometricDirect.Horizontal

@[expose] public section

/-!
# Arithmetic realizations of the relative direct image on all strata
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open GeometricStrata RelativeBetti.Geometric GeometricPeriods
open scoped Schemes

variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X)
  [IsClosedImmersion i.left] (k : ℕ)

variable {T : Piece S} (g : GaussManin)

include g in
theorem Models.images (m : Models p i k T) (t : Supports p i T.support) :
    ∀ n ≤ k, ∃ D : Image (family p i n T t), arithmetic D := by
  obtain ⟨A,hs,he,rfl,h⟩ := m
  have : Algebra.IsStandardSmooth ℂ A.R := he
  have : Smooth (Schemes.affine A.R).hom := hs
  intro n hn
  obtain ⟨B⟩ := h n hn
  exact ⟨B.image t g,B.arithmetic t g⟩

include g in
theorem simultaneous : ∃ D : Partition S univ, ∀ T ∈ D.pieces, ∃ h : Supports p i T.support,
    ∀ n ≤ k, ∃ F : Image (family p i n T h), arithmetic F := by
  obtain ⟨D,hD⟩ := partition p i k
  exact ⟨D,fun T h => ⟨(hD T h).2,Models.images p i k g (hD T h).1 (hD T h).2⟩⟩

include g in
theorem stratified : Stratified p i k arithmetic := by
  obtain ⟨D,hD⟩ := simultaneous p i k g
  refine ⟨D,fun T h => ?_⟩
  obtain ⟨u,e⟩ := hD T h
  exact ⟨u,e k le_rfl⟩

end SharpPeriods.GeometricDirect
