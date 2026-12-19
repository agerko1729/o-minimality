module

public import PeriodAlgebraicPairs.Away
public import PeriodAlgebraicPairs.GraphBound

@[expose] public section

/-!
# Ordinary periods of completed algebraic classes

For a finite-type affine pair the presentation
comes directly from its two ideals. A nonaffine
pair can use the rings of a finite open cover.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles SharpPeriods.Cech SharpPeriods.AffineRings
open SharpPeriods.Boxes SharpLN.Filtration
open scoped Classical TensorProduct

namespace SharpPeriods.AlgebraicPairs

def Consequences {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {X : Type} [TopologicalSpace X] {B : Transport.Bundle E.base.Ambient X}
    {U : Set E.base.Ambient} {F : Family B U m} (P : A.Atlas E F) : Prop :=
  (∀ k (z : A.cochains.Cohomology k),
    (∀ t (ht : t ∈ U), ∃! u, P.Integrates z ht u) ∧ ∃ d, Bounded U (P.pairing z) d) ∧
  (∀ k (s : Point K) (hs : E.base.store s ∈ U),
    letI := s.toRingHom.toAlgebra
    ∃! u : (ℂ ⊗[K] A.cochains.Cohomology k) →ₗ[ℂ] Module.Dual ℂ ((Transport.singular k).obj (B.fiber (E.base.store s))),
      ∀ z, P.Integrates z hs (u (1 ⊗ₜ[K] z))) ∧
  ∀ k s t (γ : Path s t) (_ : ∀ i, γ i ∈ U) (hs : s ∈ U) (ht : t ∈ U) x y,
    E.bundle.Travels γ k x y ↔ B.Travels γ (Transport.singular k) (P.realize.equiv k hs x) (P.realize.equiv k ht y)

theorem consequences {m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    {E : Layout A.cochains} {X : Type} [TopologicalSpace X] {B : Transport.Bundle E.base.Ambient X}
    {U : Set E.base.Ambient} {F : Family B U m} (P : A.Atlas E F) : Consequences P :=
  ⟨fun _ z => ⟨fun _ ht => P.unique z ht,P.bounded z⟩,fun _ s hs => P.comparison s hs,
    fun k _ _ γ hγ hs ht => P.realize.travels k γ hγ hs ht⟩

def Claims : Prop :=
  (∀ (K A : Type) [CommRing K] [CommRing A] [Algebra K A] [Algebra ℂ K] [Nontrivial K]
    [Algebra ℂ A] [IsScalarTower ℂ K A] [Algebra.FiniteType ℂ K] [Algebra.FiniteType ℂ A]
    (P : ClosedPair A), Consequences (P.canonical (K := K))) ∧
  (∀ (m : ℕ) (K : Type) [CommRing K] [Algebra ℂ K] [Nontrivial K] (A : Covering m K)
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    (E : Layout A.cochains) (X : Type) [TopologicalSpace X] (B : Transport.Bundle E.base.Ambient X)
    (U : Set E.base.Ambient) (F : Family B U m) (P : A.Atlas E F), Consequences P) ∧
  Conclusion Given periodFormat ∧ Conclusion Given (Counts.upper 582) ∧
    ∀ L, Converse.Integrals L → Converse.Included (Periods Formal periodFormat) L

theorem verified : Claims :=
  ⟨fun K _ _ _ _ _ _ _ _ _ _ P => consequences (P.canonical (K := K)),
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ P => consequences P,
    periods,periods_small,fun _ hL => included _ hL⟩

end SharpPeriods.AlgebraicPairs