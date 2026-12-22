module

public import Speissegger.ItineraryGraphs
public import DulacOmin.Theorems

@[expose] public section

/-!
# Ordered transitions in one o-minimal structure

There are no hypotheses about spectral type, persistence of equilibria
or bounds on time. The hypotheses are on the geometry of the itinerary.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin

namespace Speissegger.Itinerary

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {d : ℕ} {E : Set (A × Ends)} {bs : List (Block A)}

/-- A uniform geometric depth, the joint endpoint relation, and the
first positive hit of an outlet along the itinerary. -/
theorem polynomial_itinerary (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hE : Definable sourceAtoms E) (hbs : ∀ b ∈ bs, b.Named sourceAtoms)
    (hs : ∀ b ∈ bs, Suitable V E b) (hne : bs ≠ []) :
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (graph V E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S) := by
  have hm : SquarePassage sourceAtoms := squarePassage source_tests source_supply
  have hb : Returns.PlanarBound sourceAtoms := by
    intro X _ _ _ S hS
    exact family_bound source_tests hS
  exact ⟨itinerary_depth hb hp hv (fun b hk => (hbs b hk).ambient) hs,
    graph_definable hm hb hp hv hE hbs hs hne,
    fun _ hS => firstGraph_definable hm hb hp hv hE hbs hs hne hS⟩

/-- All coefficient degrees and all finite itineraries share one
o-minimal structure. The endpoint pairs and target may vary with the
coefficients. -/
theorem coefficient_itineraries :
    OMinimal sourceAtoms ∧ ExpandsRanExp sourceAtoms ∧
      ∀ (d : ℕ) (E : Set (Connector.Data d × Ends)) (bs : List (Block (Connector.Data d))),
      Definable sourceAtoms E → (∀ b ∈ bs, b.Named sourceAtoms) →
      (∀ b ∈ bs, Suitable (coefficientField d) E b) → bs ≠ [] →
      (∃ n, ∀ b ∈ bs, Depth (coefficientField d) E b n) ∧
        Definable sourceAtoms (graph (coefficientField d) E bs) ∧
        ∀ S, Definable sourceAtoms S →
          Definable sourceAtoms (firstGraph (coefficientField d) E bs S) :=
  ⟨source_oMinimal,common_expansion.expands,fun d _ _ hE hbs hs hne =>
    polynomial_itinerary (polynomial_coefficientField d) (coefficientField_definable d)
      hE hbs hs hne⟩

end Speissegger.Itinerary
