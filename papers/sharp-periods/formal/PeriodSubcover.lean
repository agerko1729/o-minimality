module

public import PeriodSubcover.Model

@[expose] public section

/-! # Independence of intrinsic periods under passage to a principal subcover -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Refinement SharpPeriods.AffineRings
namespace SharpPeriods.Subcover

variable {m l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
    {A : Covering l K} (f : Fin m → Fin l) (hf : Injective f) (h : PrincipalCorners A (kept f) (deleted f))
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)] [∀ i, Algebra.FiniteType K (A.ring i)]
    {S : Affine K} {R : Frames A} {Q : Frames (shift A f)}
    {X : Type} [TopologicalSpace X] {D : Cycles.Transport.Bundle S.Ambient X}
    {U : Set S.Ambient} {F : Family D U l} {G : Family D U m}
    {P : A.Atlas (layout A S R) F} {W : (shift A f).Atlas (layout (shift A f) S Q) G}

include hf h in
theorem verified (e : Matches f (Hom.id _) P W) :
    ∃ g : Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology (shift A f) k,
      g.toLinearMap = restrict A f k ∧ ∀ z, Homotopy.pairing W (g z) = Homotopy.pairing P z :=
  ⟨equiv A f hf h k,rfl,e.intrinsic_same⟩

end SharpPeriods.Subcover
