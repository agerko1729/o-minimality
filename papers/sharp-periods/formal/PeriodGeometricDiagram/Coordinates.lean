module

public import PeriodFreeConnection.Compare
public import PeriodAlgebraicBundleCut

@[expose] public section

/-!
# Algebraic section coordinates for a graded relative diagram class
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDiagram

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Schemes

variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  {B : Rings K G} {k : ℕ}
  (A : AlgebraicBundleCut.Ready B k)

open AlgebraicBundleBase

def section_ (w : B.H k) : Fin A.r → K := (A.basis.2 w).choose

theorem expanded (w : B.H k) : ∑ i, restricted B k (section_ A w i) (A.v i) = w :=
  (A.basis.2 w).choose_spec

variable [Algebra.Smooth ℂ K] [∀ i,Algebra.Smooth K (B.R i)]

theorem pairing (w : B.H k) (u : Pt K) (b : (B.bundle.fiber u).Betti k) :
    ∑ i, u (section_ A w i) * A.row u b i = A.value u w b := by
  have h := congrArg (fun v => A.value u v b) (expanded A w)
  rw [map_sum,LinearMap.sum_apply] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [A.read]
  exact (DFunLike.congr_fun ((A.atPoint u).scales (section_ A w i) (A.v i)) b).symm

theorem eval (w : B.H k) (x : Schemes.Point (Schemes.affine K))
    (b : (B.bundle.fiber (FreeConnection.read x)).Betti k) :
    FreeConnection.value x (A.row (FreeConnection.read x) b) (section_ A w) =
      A.value (FreeConnection.read x) w b := pairing A w _ b

end SharpPeriods.GeometricDiagram
