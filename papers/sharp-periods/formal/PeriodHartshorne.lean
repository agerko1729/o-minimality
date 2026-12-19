module

public import PeriodHartshorne.ClassPairing

@[expose] public section

/-!
# Periods of formal algebraic classes

These results concern completed de Rham complexes
realized on semialgebraic diagrams. The loci can
be singular. The integral is independent of all
choices of finite representatives and primitives.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Boxes

namespace SharpPeriods.Hartshorne

def Claims : Prop :=
  Diagram.Conclusion Given periodFormat ∧ Diagram.Conclusion Given (Counts.upper 582) ∧
  (∀ L, Converse.Integrals L → Converse.Included (Diagram.Periods Formal periodFormat) L) ∧
  (∀ (G : Diagram.Shape) (K : Type) [CommRing K] (R : Algebras G K), R.Cancel →
    (∀ u : R.Cochain, R.D (R.D u) = 0) ∧ (∀ k, R.boundaries k ≤ R.cycles k)) ∧
  ∀ (G : Diagram.Shape) (a k d : ℕ) (B : Diagram.Bundle G (RealSpace a)) (T : Diagram.Geometry B k d)
    (K : Type) [CommRing K] (R : Algebras G K) (U : Set (RealSpace a)) (M : Realization T.coords R U)
    (h : U ⊆ T.valid) (c : R.Cohomology k),
    (∀ t ∈ U, ∃! v : (B.fiber t).H k → ℂ, Evaluates T M c t v) ∧
    (∀ b m N r (Z : Diagram.Branch b a m N r), M.Semialgebraic → Z.pairing = pairing T M h c →
      (∀ y ∈ Z.domain, suffix y ∈ U) → ∃ n, Z.Price (Counts.upper 582 n))

theorem verified : Claims :=
  ⟨periods,periods_small,fun _ h => included h _,fun _ _ _ R h => ⟨R.squared h,R.complex h⟩,
    fun _ _ _ _ _ T _ _ _ _ M h c =>
      ⟨fun _ ht => unique T M h c ht,fun _ _ _ _ _ hs he hv => (formal T M h c hs he hv).price⟩⟩

end SharpPeriods.Hartshorne