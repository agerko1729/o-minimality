module

public import PeriodSchemes.Displayed

public import PeriodSchemes.Travel

@[expose] public section

/-!
# Lifting the real coordinates to the actual scheme base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Cycles.Transport SharpLN.LN Boxes

variable {K : Type} [CommRing K] [Algebra ℂ K] (E : AffineRings.Affine K)
  {b : ℕ} (U : Set (RealSpace (b+E.dim)))

def Used := ∀ z ∈ U, ∃ s : Point (affine K), atSlot s E = suffix z

theorem coordinates_embedding : Topology.IsEmbedding (fun s : Point (affine K) => atSlot s E) :=
  (Topology.IsEmbedding.subtypeVal.comp (displayHomeo E).isEmbedding).comp (affineHomeo K).symm.isEmbedding

namespace Used

variable {E U} (h : Used E U)

def point (z : U) : Point (affine K) := (h z.val z.2).choose

theorem slot (z : U) : atSlot (h.point z) E = suffix z.val := (h z.val z.2).choose_spec

theorem continuous : Continuous h.point := by
  apply (coordinates_embedding E).continuous_iff.mpr
  rw [show (fun s => atSlot s E) ∘ h.point = suffix ∘ Subtype.val from funext h.slot]
  exact continuous_suffix.comp continuous_subtype_val

end Used

variable {X Y : Space} (p : X ⟶ affine K) (f : Y ⟶ X) (k : ℕ)

def sendClass (s : Point (affine K)) {a : E.Ambient} (he : atSlot s E = a)
    (c : betti p f s k) : (singular k).obj ((bundle p E f).fiber a) :=
  he ▸ bettiEquiv p s f E k c

theorem send_travels {s t : Point (affine K)} {a d : E.Ambient}
    (hs : atSlot s E = a) (ht : atSlot t E = d) (γ : Path s t) (δ : Path a d)
    (he : ∀ i, atSlot (γ i) E = δ i) (x : betti p f s k) (y : betti p f t k) :
    Travels p f k γ x y ↔ (bundle p E f).Travels δ (singular k)
      (sendClass E p f k s hs x) (sendClass E p f k t ht y) := by
  subst a
  subst d
  have hh : γ.map (continuous_coordinates E) = δ := Path.ext (funext he)
  rw [← hh]
  exact slot_travels p f E k γ x y
end SharpPeriods.Schemes
