module

public import Speissegger.Analytic
public import Speissegger.Analytic.Connecting
public import Speissegger.Analytic.Neighborhood
public import Speissegger.Analytic.Unique

@[expose] public section

/-! # Compact analytic first hits and localized itinerary graphs -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Analytic
open Itinerary

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {H Y : Set (A × Plane)}
  {E : Set (A × Ends)} {bs : List (Block A)}
  {a : A} {γ : ℝ → Plane}

theorem analytic_hits (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hH : Definable sourceAtoms H) (hY : Definable sourceAtoms Y) (hsub : Recovery.within B H) :
    Definable sourceAtoms (hits B V H Y) ∧ Definable sourceAtoms (markedHits B V H Y) := by
  have hm := markedHits_definable (compact_coverage (hB.prod (isCompact_closedBall _ _))) hB hb ha hH hY hsub
  exact ⟨hits_of_marks hm,hm⟩

theorem analytic_itinerary (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1))
    (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B)
    (h : ∀ b ∈ bs, b.Named sourceAtoms ∧ Boxed B b ∧ Suitable V E b) (hne : bs ≠ []) :
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (Itinerary.graph V E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S) :=
  itinerary (compact_coverage hB) hB hb ha hE he h hne

theorem analytic_localized
    (ha : ∀ p ∈ Metric.closedBall (0 : Plane) 1, AnalyticAt ℝ V (a,p))
    (hc : ContinuousOn γ (Icc 0 1)) (hin : MapsTo γ (Icc 0 1) (Metric.ball 0 1))
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Localized V a γ := by
  obtain ⟨B,hab,hB,hb,ha⟩ := compact_chart ha
  exact localized_box (compact_coverage hB) hB hb ha hab hc hin hx hy

end Speissegger.Analytic
