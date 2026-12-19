module

public import PeriodSchemes.Transport
public import PeriodSchemes.Slots

@[expose] public section

/-!
# Agreement of intrinsic transport with that in parameter coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

variable {X Y : Space} {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K) (f : Y ⟶ X) (E : AffineRings.Affine K) (k : ℕ)

theorem betti_slots (s : Point (affine K)) (c : betti p f s k) :
    bettiEquiv p s f E k c = (encoding p f E).equiv k s (identify p f s k c) := by
  let H := singular k
  change H.map (pairIso p s f E).hom c = (H.map (geometricPair p f s).hom ≫ H.map ((encoding p f E).iso s).hom) c
  rw [pairIso_eq,← Functor.map_comp]
  rfl

variable {s t : Point (affine K)} (γ : Path s t)

theorem slot_travels (c : betti p f s k) (d : betti p f t k) :
    Travels p f k γ c d ↔ (bundle p E f).Travels (γ.map (continuous_coordinates E)) (singular k)
      (bettiEquiv p s f E k c) (bettiEquiv p t f E k d) := by
  rw [betti_slots,betti_slots]
  exact (encoding p f E).travels _ k _ _
end SharpPeriods.Schemes
