module

public import PeriodGeometricDirect.Chart

@[expose] public section

/-!
# A finite frontier partition with period bases on every piece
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

def Models (T : Piece S) : Prop :=
  ∃ (A : Site S) (hs : Smooth A.space.hom), Algebra.IsStandardSmooth ℂ A.R ∧
    @Site.piece _ A hs = T ∧ ∀ n ≤ k, Nonempty (Basis p i n A.enter)

omit [CompactSpace S.left] in
theorem generic_models : Generic (Models p i k) (Supports p i) := by
  apply GeometricStrata.generic
  intro A _
  obtain ⟨a,ha,h⟩ := chart p i k A.enter
  let B := A.shrink a ha
  obtain ⟨hs,ht⟩ := h a dvd_rfl
  have : Algebra.IsStandardSmooth ℂ B.R := hs
  have he : Smooth B.space.hom := affine_smooth
  exact ⟨a,ha,he,B,he,hs,rfl,ht⟩

theorem partition : ∃ D : Partition S univ, ∀ T ∈ D.pieces, Models p i k T ∧ Supports p i T.support :=
  (generic_models p i k).all (selectable p i)

end SharpPeriods.GeometricDirect
