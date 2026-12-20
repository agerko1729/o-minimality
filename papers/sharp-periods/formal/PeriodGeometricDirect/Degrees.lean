module

public import PeriodGeometricDirect.Zero
public import PeriodGeometricDirect.Realize
public import PeriodRelativeBettiDegrees.Image

@[expose] public section

/-!
# One frontier partition admits de Rham realizations in all degrees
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

def All (R : Selection) : Prop :=
  ∃ D : Partition S univ, ∀ T ∈ D.pieces, ∃ h : Supports p i T.support,
    ∀ n, ∃ F : Image (family p i n T h), R F

theorem Models.high (n : ℕ) {T : Piece S} (m : Models p i k T) (t : Supports p i T.support)
    (u : ∀ s, Subsingleton (Schemes.betti p i s n)) :
    ∃ F : Image (family p i n T t), arithmetic F := by
  obtain ⟨A,hs,he,rfl,h⟩ := m
  have : Algebra.IsStandardSmooth ℂ A.R := he
  have : Smooth (Schemes.affine A.R).hom := hs
  obtain ⟨B⟩ := h 0 (Nat.zero_le _)
  apply zero_image B.deRham.D
  intro x
  have := u (Schemes.along A.enter x)
  exact (Schemes.rebase p i n A.enter x).injective.subsingleton

theorem bounded (h : ∀ s n, k ≤ n → Subsingleton (Schemes.betti p i s n)) (g : GaussManin) :
    All p i arithmetic := by
  obtain ⟨D,hD⟩ := partition p i k
  refine ⟨D,fun T hT => ?_⟩
  obtain ⟨M,t⟩ := hD T hT
  refine ⟨t,fun n => ?_⟩
  rcases le_total n k with hn | hn
  · exact Models.images p i k g M t n hn
  exact Models.high p i k n M t (fun s => h s n hn)

theorem all (g : GaussManin) : All p i arithmetic := by
  obtain ⟨n,h⟩ := RelativeBetti.Degrees.bound p i
  exact bounded p i n h g

end SharpPeriods.GeometricDirect
