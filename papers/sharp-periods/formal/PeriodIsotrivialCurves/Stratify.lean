module

public import PeriodIsotrivialCurves.Fiber

@[expose] public section

/-!
# Simultaneous admissible intrinsic variations on smooth strata of locally trivial curves
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}

open Schemes (affine)
open DeligneFamilies (PureAt)
open GeometricStrata RelativeBetti.Geometric
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  [LocallyOfFiniteType L.hom] [CompactSpace L.left] (p : L ⟶ affine K) (i : Z ⟶ L)
  [IsClosedImmersion i.left] (k : ℕ)
def Pieces [PureAt p i] (T : Piece (affine K)) :=
  ∃ (A : Site (affine K)) (_ : Algebra.IsStandardSmooth ℂ A.R)
    (hs : Smooth A.space.hom) (u : Supports p i A.support),
    @Site.piece _ A hs=T ∧ Systems p i k A.enter u

def Conclusion := ∃ (_ : PureAt p i) (D : Partition (affine K) univ),∀T∈D.pieces,Pieces p i k T

theorem strata [IsFinite (i ≫ p).left] [Etale (i ≫ p).left] [IsSeparated p.left] [SmoothOfRelativeDimension 1 p.left]
    (e : Local p) : Conclusion p i k := by
  obtain ⟨h,D,v⟩ := DeligneProjectiveCurves.curves p i e.curves k
  refine ⟨h,D,fun T b => ?_⟩
  obtain ⟨A,a,c,u,f,t⟩ := v T b
  exact ⟨A,a,c,u,f,all p i k A.enter u (e.pull A.enter).generic t⟩


end SharpPeriods.IsotrivialCurves
