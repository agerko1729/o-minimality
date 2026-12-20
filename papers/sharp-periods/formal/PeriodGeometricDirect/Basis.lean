module

public import PeriodGeometricDirect.Transport
public import PeriodAlgebraicBundleRealization.Dense

@[expose] public section

/-!
# Relative de Rham and Betti bases above an affine chart of any base
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open AlgebraicBundleDiagram AlgebraicBundleSheet GeometricDiagram
open scoped AffineRings Schemes
open Hyperdescent.Pair
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite

variable {K : Type} [CommRing K] [Algebra ℂ K]
  {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom]
  (p : X ⟶ S) (i : Y ⟶ X) (k : ℕ) (j : Schemes.affine K ⟶ S)

structure Basis where
  shape : Diagram.Shape
  ring : Rings K shape
  [smooth : ∀ t, Algebra.Smooth K (ring.R t)]
  deRham : AlgebraicBundleCut.Ready ring k
  betti : Link ring k p i (points j) univ
attribute [instance] Basis.smooth

theorem away {a b : K} (e : a ∣ b) :
    MapsTo (pre (Subcover.put ℂ b)) univ (active a) := by
  intro x _
  have h : IsUnit (algebraMap K (Subcover.Loc b) a) := IsLocalization.Away.isUnit_of_dvd b e
  exact (h.map x.toRingHom).ne_zero

theorem affine_smooth [Algebra.Smooth ℂ K] : Smooth (Schemes.affine K).hom :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)

variable [Algebra.FiniteType ℂ K] [IsDomain K]
  {G : Diagram.Shape} (B : Rings K G) [∀ i,Algebra.Smooth ℂ (B.R i)]
  (a : K) (ha : a ≠ 0) (U : Link B k p i (points j) (active a))

include ha U in
theorem shrink : ∃ d : K, d ≠ 0 ∧ ∀ b : K,d ∣ b →
    Algebra.IsStandardSmooth ℂ (Schemes.Away b) ∧ Nonempty (Basis p i k (Schemes.principal b ≫ j)) := by
  obtain ⟨c,hc,h⟩ := AlgebraicBundleRealization.dense B k
  refine ⟨a*c,mul_ne_zero ha hc,fun b hb => ?_⟩
  obtain ⟨hs,D,v,hd,hv,⟨R⟩⟩ := h b ((dvd_mul_left c a).trans hb)
  refine ⟨hs,⟨{shape := G,ring := D,smooth := hd,deRham := R,betti := ?_}⟩⟩
  exact U.restrict hv (away ((dvd_mul_right a c).trans hb))

end SharpPeriods.GeometricDirect
