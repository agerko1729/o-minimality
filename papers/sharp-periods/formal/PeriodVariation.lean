module

public import PeriodVariation.Integral

@[expose] public section

/-!
# Horizontality of the ordinary period functional

A finite system of intrinsic classes suffices. For a basis,
one fundamental matrix transports all initial Betti
functionals simultaneously.
-/

noncomputable section
set_option autoImplicit false

open SharpLN.LN Set Matrix SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Cycles.Transport
open scoped Classical

namespace SharpPeriods.Variation

variable {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] [Algebra.FiniteType ℂ K] {m k l r : ℕ} {A : Covering m K}
    [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
    [∀ i, Algebra.FiniteType K (A.ring i)]
    {E : Layout A.cochains} {t : Fin l → K} {d : Fin l → Derivation ℂ K K}
    {X : Type} [TopologicalSpace X] {B : Cycles.Transport.Bundle E.base.Ambient X}
    {V : Set E.base.Ambient} {C : Family B V m} (H : A.Atlas E C)
    (hc : Coordinates t d) (Q : Chart E.base t) (hV : Q.region ⊆ V)


include hc hV in
theorem verified :
    (∀ β : Classes B k, Parallel B k Q.region β → ∀ c : Homotopy.Cohomology A k,
      FiniteClass (gauss A k) d c → Differentiates H Q β d c) ∧
    (∀ (e : Module.Basis (Fin r) K (Homotopy.Cohomology A k))
        (U : Set E.base.Ambient) (P : Product B U), P.Joint → Q.region ⊆ U →
      ∃ S, Horizontal.Fundamental Q.domain (Q.coefficients (matrix (gauss A k) d e)) S ∧
        ∀ x ∈ Q.domain, ∀ γ : Path (Q.point 0) (Q.point x), (∀ a, γ a ∈ U) →
          ∀ c b, B.Travels γ (singular k) c b → atClass H Q e x b = S x *ᵥ atClass H Q e 0 c) :=
  ⟨fun β hβ _ h => finite_horizontal H hc Q hV β hβ h,
    fun e _ P hP hU => transport_matrix H hc Q hV P hP hU e⟩

end SharpPeriods.Variation
