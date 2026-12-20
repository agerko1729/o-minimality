module

public import PeriodGeometricDirect.Diagrams
public import PeriodGeometricDirect.Horizontal
public import PeriodGeometricSingle.Algebraic
public import PeriodGeometricStrata.Periods

@[expose] public section

/-!
# Recovering arbitrary lists of smooth affine forms on the Betti strata
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open GeometricStrata GeometricSingle Hyperdescent.Single
open AlgebraicBundleSheet GeometricPeriods DeRham
open RelativeBetti.Geometric
open scoped Schemes AffineRings
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite

variable {K R : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
  [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
  [Algebra.FiniteType ℂ R] [Algebra.Smooth K R]
  (U : Schemes.Regions (AlgSphere.Single.fullCover R) (mark R))
  (S : Emb K) (E : Emb R) {k b w : ℕ} (Ω : Fin w → Omega K R k) (hΩ : ∀ j,d K R k (Ω j) = 0)
  (V : AlgebraicBundle.Locus.Domain (Schemes.affine K) b) (hV : AlgebraicBundle.Locus.Semialgebraic V)
  (g : GaussManin)

include E hV g in
theorem forms : Generic (Represented (proj K R) (mark R) k V (values U S Ω hΩ) arithmetic)
    (Supports (proj K R) (mark R)) := by
  intro A hA
  have : ∀ i,Algebra.Smooth K ((rings K R).R i) := fun _ => inferInstanceAs (Algebra.Smooth K R)
  obtain ⟨D,W,ho,he,hs,B,v,hr,hv,⟨T⟩⟩ := diagram (rings K R) k A
  have := hs
  have : Smooth D.space.hom := affine_smooth
  have := hr
  have ht : Supports (proj K R) (mark R) D.support :=
    Productive.mono hA (preimage_mono (he.subset.trans inter_subset_right))
  let e := Schemes.spec_recover D.enter
  let J := comparisonLink v hv D.enter e ht k
  let F := AlgebraicBundleRealization.connection T
  let M := J.image T F (g T).2
  refine ⟨D.piece,⟨ht,M,J.arithmetic T F (g T).2 (g T).1,?_⟩,W,ho,he⟩
  exact GeometricSingle.algebraic v hv D.enter e ht U S E T F (g T).2 Ω hΩ V hV

end SharpPeriods.GeometricDirect
