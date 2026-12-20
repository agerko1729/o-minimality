module

public import PeriodGeometricDirect.Strata
public import PeriodAlgebraicBundleRealization.Operator

@[expose] public section

/-!
# A flat realization of the relative derived image from the Gauss–Manin equation
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open AlgebraicBundleDiagram AlgebraicBundleCut GeometricDiagram GeometricPeriods GeometricStrata
open AlgebraicBundleRealization (connection)
open scoped Schemes

/-- The differential equation and the arithmetic of its algebraic connection. -/
def GaussManin : Prop :=
  ∀ {K : Type} [CommRing K] [Algebra ℂ K] [IsDomain K] [Algebra.Smooth ℂ K]
    {G : Diagram.Shape} {B : Rings K G} [∀ j,Algebra.Smooth K (B.R j)]
    {k : ℕ} (T : Ready B k), FreeConnection.Arithmetic T.D (connection T) ∧ Equation T (connection T)

variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p : X ⟶ S} {i : Y ⟶ X}
  [IsClosedImmersion i.left] {k : ℕ}
variable {K : Type} [CommRing K] [Algebra ℂ K] [IsDomain K] [Algebra.Smooth ℂ K]
  [Smooth (Schemes.affine K).hom] {f : Schemes.affine K ⟶ S}
  (D : Basis p i k f) (h : RelativeBetti.Geometric.Supports p i (range f.left)) (g : GaussManin)

def Basis.image : Image (change p i k f h) :=
  (D.betti.changed h).image D.deRham (connection D.deRham) (g D.deRham).2

theorem Basis.arithmetic : GeometricPeriods.arithmetic (D.image h g) :=
  (D.betti.changed h).arithmetic _ _ _ (g D.deRham).1

theorem Basis.evaluates (w : D.ring.H k) (x : Schemes.Point (Schemes.affine K))
    (b : (change p i k f h).cycles x) :
    (D.image h g).period (FreeConnection.section_ (GeometricDiagram.section_ D.deRham w)) x b =
      D.deRham.value (FreeConnection.read x) w (((D.betti.changed h).point x).symm b) :=
  (D.betti.changed h).period D.deRham _ _ w x b

end SharpPeriods.GeometricDirect
