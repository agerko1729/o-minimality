module

public import PeriodRelativeBettiTravel.Pieces
public import PeriodRelativeBettiTravel.Transport

@[expose] public section

/-!
# Affine coordinates for the transported classes of a smooth hypercover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Set Schemes RelativeBetti AlgebraicGeometry
open scoped Schemes AffineRings

namespace Layout

variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {N : ℕ} {X Y : Space} {i : Y ⟶ X} {C : Hypercover.Pair i N N} {p : X ⟶ affine K}
  (A : Layout C p) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

attribute [local instance] baseFinite

section

variable {k : ℕ} (hk : k+2 ≤ N) {x y : Character K} (γ : Path x y)
  (v : (A.rings.bundle.fiber x).H k) (w : (A.rings.bundle.fiber y).H k)

theorem forward (h : A.rings.bundle.Travels γ k v w) :
    Schemes.Travels p i k (γ.map continuous_spec) (A.classes hk x v) (A.classes hk y w) :=
  A.frame.forward continuous_spec hk γ v w h

theorem travels {U : Set (affine K).left} (hU : Supports C p U)
    (hγ : ∀ t, origin (specMap (γ t)) ∈ U) :
    A.rings.bundle.Travels γ k v w ↔
    Schemes.Travels p i k (γ.map continuous_spec) (A.classes hk x v) (A.classes hk y w) :=
  A.frame.travels continuous_spec hk γ v w hU hγ

theorem away {b : K} (hb : Supports C p (principal b)) (hγ : ∀ t, γ t b ≠ 0) :
    A.rings.bundle.Travels γ k v w ↔
    Schemes.Travels p i k (γ.map continuous_spec) (A.classes hk x v) (A.classes hk y w) :=
  A.travels hk γ v w hb fun t => (principal_iff _ _).mpr (hγ t)

end

theorem generic [IsDomain K] :
    ∃ b : K, b ≠ 0 ∧ ∀ (k : ℕ) (hk : k+2 ≤ N) (x y : Character K) (γ : Path x y),
      (∀ t, γ t b ≠ 0) → ∀ (v : (A.rings.bundle.fiber x).H k) (w : (A.rings.bundle.fiber y).H k),
      A.rings.bundle.Travels γ k v w ↔
        Schemes.Travels p i k (γ.map continuous_spec) (A.classes hk x v) (A.classes hk y w) := by
  obtain ⟨b,hb,h⟩ := Pair.generic C p
  exact ⟨b,hb,fun _ hk _ _ γ hγ v w => A.away hk γ v w h hγ⟩

end Layout

end SharpPeriods.Hyperdescent.Pair
