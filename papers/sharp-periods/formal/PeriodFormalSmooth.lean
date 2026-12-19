module

public import PeriodFormalSmooth.SmoothPeriod

@[expose] public section

/-!
# Smooth presentations and the intrinsic relative period

The ideals and their loci may be singular.
The hypothesis on the ambient rings is
formal smoothness over the base.
-/

noncomputable section

set_option autoImplicit false

open Set SharpPeriods.Cycles SharpPeriods.Cech SharpPeriods.AffineRings SharpPeriods.AlgebraicPairs
open SharpPeriods.Embeddings

namespace SharpPeriods.FormalSmooth

def Claims : Prop :=
  (∀ (K B ι : Type) [CommRing K] [CommRing B] [Algebra K B] [Algebra ℂ K] [Algebra ℂ B] [IsScalarTower ℂ K B]
    [Algebra.FormallySmooth K B] (p : MvPolynomial ι K →ₐ[K] B) (_ : Function.Surjective p) (J : Ideal B),
    (∀ n, Function.Surjective (project p J n)) ∧ Acyclic p J) ∧
  (∀ (m : ℕ) (K : Type) [CommRing K] [Algebra ℂ K] (A : Covering m K)
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FormallySmooth K (A.ring i)] (P : Generators A) (k : ℕ), Function.Bijective (P.π.induced k)) ∧
  ∀ (m : ℕ) (K : Type) [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K]
    (A : Covering m K) [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FormallySmooth K (A.ring i)]
    (E : Layout A.cochains) (X : Type) [TopologicalSpace X] (D : Transport.Bundle E.base.Ambient X)
    (U : Set E.base.Ambient) (F : Family D U m) (H : A.Atlas E F) (k : ℕ),
    ∃ v : A.cochains.Cohomology k ≃ₗ[K] Homotopy.Cohomology A.singular k,
      (∀ z, Homotopy.pairing H.singular (v z) = H.pairing z) ∧
      ∀ z : Homotopy.Cohomology A.singular k, ∃ d, AlgebraicPairs.Bounded U (Homotopy.pairing (A := A.singular) H.singular z) d

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ p hp J => poincare p J hp,
    fun _ _ _ _ _ _ _ _ P k => (columns P).bijective k,
    fun _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ _ H k =>
      ⟨A.singularComparison k,H.singular_period,Homotopy.bounded H.singular⟩⟩

end SharpPeriods.FormalSmooth