module

public import PeriodRelativeBettiStack.Transport

@[expose] public section

/-!
# Betti descent through a simultaneous resolution of a finite algebraic diagram
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open DiagramStack RelativeBetti
open scoped Schemes AffineRings
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite

variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    (S : Rings K G) [∀ i, Algebra.FiniteType ℂ (S.R i)] (N : ℕ)

/-- Fix the desired range of cohomological degrees. The
simultaneously resolved diagram and the finite pure-dimensional
partition can be chosen independently of the selected degree. -/
def Conclusion := ∃ (M : DiagramCover.Resolution S N) (A : Layout S M),
  (∀ j, Algebra.Smooth ℂ (A.rings.R j)) ∧
  (∀ k (hk : k+2 ≤ N) (x : Pt K), ∀ z : (A.rings.bundle.fiber x).cycles k,
    A.linear hk x ((A.rings.bundle.fiber x).classOf k z) =
      (S.bundle.fiber x).classOf k ⟨project _ _ _ z.val,(A.computes hk x).cycles z.prop⟩) ∧
  (∀ k (hk : k+2 ≤ N) (x y : Pt K) (γ : Path x y) a b, Related A.rings γ k a b →
    Related S γ k (A.linear hk x a) (A.linear hk y b)) ∧
  ∃ D : Geometric.Partition (affine K) univ, ∀ T ∈ D.pieces, Perverse.Pure T ∧ A.Works T.support

theorem conclusion : Conclusion S N := by
  obtain ⟨M⟩ := DiagramCover.resolve S N
  let A := DiagramStack.standard S M
  exact ⟨M,A,fun _ => inferInstance,fun _ hk x z => (A.computes hk x).classOf z,
    fun _ hk _ _ γ a b => A.forward γ hk a b,A.strata⟩

structure Claims : Prop where
  compare : ∀ {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    (S : Rings K G) [∀ i, Algebra.FiniteType ℂ (S.R i)] (N : ℕ), Conclusion S N
  generic : ∀ {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [IsDomain K]
    (S : Rings K G) [∀ i, Algebra.FiniteType ℂ (S.R i)] {N : ℕ} (M : DiagramCover.Resolution S N)
    (A : Layout S M), ∃ q : K, q ≠ 0 ∧ ∀ (k : ℕ) (hk : k+2 ≤ N) (x y : Pt K) (γ : Path x y),
      (∀ t, γ t q ≠ 0) → ∀ a b, Related A.rings γ k a b ↔ Related S γ k (A.linear hk x a) (A.linear hk y b)

theorem verified : Claims where
  compare := conclusion
  generic _ _ _ _ A := A.generic

end SharpPeriods.Hyperdescent.Stack
