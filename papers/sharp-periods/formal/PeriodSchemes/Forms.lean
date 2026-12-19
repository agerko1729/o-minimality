module

public import PeriodSchemes.Complexity

@[expose] public section

/-!
# Local de Rham cocycles on the complex schemes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

namespace Frame

variable {X Y : Space} {m : ℕ} {C : Cover X m} (E : Frame C)
  {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (B : AffineRings.Affine K)
  (f : Y ⟶ X) [IsClosedImmersion f.left] {U : Set B.Ambient} {k N j : ℕ}

abbrev Forms (U : Set B.Ambient) := Diagram.Charted.Forms ((E.data p B f).charts U).coords

/-- Ambient local forms with the total cocycle equations on the
chart intersections. The ordinary space is the complex scheme.
Neither smoothness of the pair nor affineness of the diagonal
is required. -/
def presentation (h : (E.complex p B f).Bounded U k N j) (Ω : E.Forms p B f U)
    (hb : Ω.Bounded k N j) (hr : ∀ t ∈ U, Ω.Regular t k) (hc : ∀ t ∈ U, Cech.Closed Ω t k) :
    Cech.Presentation B.dim (Point X) N (j+14) where
  bundle := bundle p B f
  used := U
  count := m
  family := family p B f C U
  diagram := E.diagram p B f U
  realization := (E.placement p B f U).realization
  dimension := k
  base := h.geometry
  valid := Subset.rfl
  forms := Ω
  bounded := hb.widen (by omega)
  equations t ht := (Cech.cocycle_iff _ _ _).mpr ⟨hr t ht,hc t ht⟩

end Frame
end SharpPeriods.Schemes
