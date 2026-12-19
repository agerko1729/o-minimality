module

public import PeriodRefinement.Compare

@[expose] public section

/-! # Intrinsic pullback and ordinary period comparison for a refinement -/

noncomputable section
set_option autoImplicit false
open Set SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.AffineRings
namespace SharpPeriods.Refinement

variable {m l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {A : Covering l K} {B : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)] [∀ i, Algebra.FiniteType K (A.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    {S : Affine K} {R : Frames A} {Q : Frames B}
    {X : Type} [TopologicalSpace X] {D : Cycles.Transport.Bundle S.Ambient X}
    {U : Set S.Ambient} {F : Family D U l} {G : Family D U m}
    {P : A.Atlas (layout A S R) F} {W : B.Atlas (layout B S Q) G}

theorem verified (f : Fin m → Fin l) (b : Hom (shift A f) B) (h : Matches f b P W)
    (z : Homotopy.Cohomology A k) :
    (generators B).π.induced k (intrinsic f b k z) = pull f k b ((generators A).π.induced k z) ∧
      Homotopy.pairing W (intrinsic f b k z) = Homotopy.pairing P z :=
  ⟨intrinsic_projects f b z,h.intrinsic_same z⟩

end SharpPeriods.Refinement
