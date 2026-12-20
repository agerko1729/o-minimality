module

public import PeriodAlgebraicBundleHypercover.Partition

@[expose] public section

/-! # Simultaneous full comparison on the smooth strata of an arbitrary singular pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHypercover
open CategoryTheory AlgebraicGeometry RelativeBetti.Geometric GeometricStrata GeometricDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry
open AlgebraicBundleDiagram AlgebraicBundleSheet
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X)
  [IsClosedImmersion i.left] (k : ℕ)
namespace Resolved
variable {p i k} (Z : Resolved p i k)
local instance domain : IsDomain (Schemes.Away Z.a) := IsLocalization.Away.isDomain _ Z.nonzero
variable (h : Supports p i Z.piece.support)
abbrev g : Schemes.affine (Schemes.Away Z.a) ⟶ S := Schemes.principal Z.a ≫ Z.chart.enter
abbrev family (j : ℕ) := GeometricStrata.change p i j Z.g h
abbrev chain (j : ℕ) (hj : j≤k) : Link Z.model.ring j p i (points Z.g) univ := Z.link j hj
attribute [local instance] Affine.scalar AlgebraicBundleBase.baseModule
def Equivalent (j : ℕ) (hj : j≤k) (D : GeometricPeriods.Image (Z.family h j)) :=
  ∃!e,Affine.Computes (K:=Schemes.Away Z.a) D ((Z.chain j hj).changed (g:=Z.g) h) e ∧ Affine.Covariant (K:=Schemes.Away Z.a) D (Z.model.deRham j hj) e
theorem comparisons (j : ℕ) (hj : j≤k) (D : GeometricPeriods.Image (Z.family h j))
    (hr : AlgebraicBundle.RegularSingular D.F) : Z.Equivalent h j hj D :=
  Affine.comparison (K:=Schemes.Away Z.a) D (Z.model.deRham j hj) ((Z.chain j hj).changed (g:=Z.g) h) hr
def All : Prop :=
  AlgebraicBundleApproach.Surjects Z.model.ring ∧ ∀ (j : ℕ) (hj : j≤k),
    (∃ D : GeometricPeriods.Image (Z.family h j),GeometricPeriods.arithmetic D ∧ Z.Equivalent h j hj D) ∧
    ∀ D : GeometricPeriods.Image (Z.family h j),AlgebraicBundle.RegularSingular D.F → Z.Equivalent h j hj D
theorem all : Z.All h := by
  refine ⟨Z.model.paths,fun j hj => ⟨?_,Z.comparisons h j hj⟩⟩
  let D := GeometricGlobal.image (Z.family h j) 0
  have hr := GeometricGlobal.regular (Z.family h j) 0
  exact ⟨D,(GeometricComparison.regular_iff D GeometricDirect.gaussManin).mp hr,Z.comparisons h j hj D hr⟩
end Resolved

def Result := ∃H : Partition S univ,∀T∈H.pieces,
  ∃(Z : Resolved p i k) (h : Supports p i Z.piece.support),Z.piece=T ∧ Z.All h
theorem comparison_all : Result p i k := by
  obtain ⟨H,h⟩ := partition p i k
  refine ⟨H,fun T ht => ?_⟩
  obtain ⟨⟨Z,rfl⟩,hz⟩ := h T ht
  exact ⟨Z,hz,rfl,Z.all hz⟩

structure Claims : Prop where
  comparison : ∀ {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X)
    [IsClosedImmersion i.left] (k : ℕ),Result p i k
  whole : ∀{S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
    (D : GeometricPeriods.Image P) (C : AlgebraicBundle.Chart D.M) {N : ℕ}
    (F : Hypercover.Pair (marked D C) N N) (A : Hyperdescent.Pair.Layout F (param D C))
    (h : Hyperdescent.Pair.Supports F (param D C) univ) (hk : P.degree+2 ≤ N)
    [SmoothTerms (rings D C F A)],AlgebraicBundle.RegularSingular D.F →
      ∃!e,Compares D C (rings D C F A) (presentation D C F A) (links D C F A h hk) e
theorem verified : Claims := ⟨@comparison_all,@whole⟩
end SharpPeriods.AlgebraicBundleHypercover
