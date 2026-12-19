module

public import PeriodSchemes.Geometry
public import PeriodSchemes.Betti
public import PeriodCech.Travel

@[expose] public section

/-!
# Transport and the diagram of a scheme-theoretic pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

namespace Regions

variable {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
  (T : Regions C f) {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K) (E : AffineRings.Layout (T.covering p).cochains) (k : ℕ)

def comparison (s : Point (affine K)) :
    (E.bundle.fiber (atSlot s E.base)).H k ≃ (singular k).obj (pairAt p s f) :=
  ((T.realization p E univ).equiv k (mem_univ _)).trans (bettiEquiv p s f E.base k).symm

variable {s t : Point (affine K)} (γ : Path (atSlot s E.base) (atSlot t E.base))

/-- The comparison respects both endpoints over the whole path. -/
theorem comparison_travels
    (c : (singular k).obj (pairAt p s f)) (d : (singular k).obj (pairAt p t f)) :
    E.bundle.Travels γ k ((T.comparison p E k s).symm c) ((T.comparison p E k t).symm d) ↔
      (bundle p E.base f).Travels γ (singular k) (bettiEquiv p s f E.base k c)
        (bettiEquiv p t f E.base k d) :=
  (T.realization p E univ).travels_symm k γ (fun _ => mem_univ _) (mem_univ _) (mem_univ _) _ _

end Regions
end SharpPeriods.Schemes
