module

public import PeriodRelativeBettiSingle.Based

@[expose] public section

/-!
# Affine singular homology as one diagram, including arbitrary base change
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Single

open scoped BigOperators

open Set CategoryTheory Schemes AlgebraicGeometry Cycles.Chains
open scoped AffineRings Schemes

def Claims : Prop :=
  ∀ (K R : Type) [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
    [Algebra K R] [IsScalarTower ℂ K R] (k : ℕ),
    (∀ (x y : Character K) (γ : Path x y) (v : (system K R x).H k) (w : (system K R y).H k),
      (bundle K R).Travels γ k v w ↔
        Schemes.Travels (proj K R) (mark R) k (γ.map continuous_spec)
          (classes K R k x v) (classes K R k y w)) ∧
    (∀ (T : Space) (u : T ⟶ affine K) (s : Point T) [IsClosedImmersion s.left],
      (∀ v : (source K R u s).H k,
        overLinear K R u k s ((source K R u s).identify k v) = overClasses K R u k s v) ∧
      (∀ (z : Chain (first (source K R u s)) k) (hz : IsCycle ∅ k z),
        Represents (range (along (fiberMap (pr₂ (proj K R) u) s (pullMap (proj K R) u (mark R))))) k
          (mapping (asMap (actualOver K R u s)) k z)
          (overClasses K R u k s ((source K R u s).project k (lift _ k z hz)))) ∧
      (∀ (t : Point T) [IsClosedImmersion t.left] (γ : Path s t)
        (v : (source K R u s).H k) (w : (source K R u t).H k),
        (bundle K R).Travels (γ.map (character_continuous K u)) k v w ↔
          Schemes.Travels (pr₂ (proj K R) u) (pullMap (proj K R) u (mark R)) k γ
            (overClasses K R u k s v) (overClasses K R u k t w)))

theorem verified : Claims := by
  intro K R _ _ _ _ _ _ k
  refine ⟨fun _ _ γ v w => travels K R k γ v w,?_⟩
  intro T u s _
  exact ⟨over_apply K R u k s,over_image K R u k s,fun _ _ γ v w => over_travels K R u k γ v w⟩

end SharpPeriods.Hyperdescent.Single
