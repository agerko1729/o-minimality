module

public import Speissegger.Frechet.Local
public import Speissegger.Frechet.Euclidean
public import Speissegger.Analytic.Language

@[expose] public section

/-!
# Planar analytic passages along a compact path

All relations use the same expansion of the real ordered field.
The local conclusions require joint analyticity only at the reference
parameter along the path and nonzero velocity at the path's endpoints.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet

set_option autoImplicit false

def ExactLocal {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (M : Gauge) (V : A × Plane → Plane) (a : A) (γ : ℝ → Plane) :=
  ∃ B ∈ 𝓝 a, Definable sourceAtoms B ∧ ∃ δ > (0:ℝ),
    ∀ S, Definable sourceAtoms S →
      DulacOmin.Named.Names Analytic.realLanguage (cut M V γ B δ S) ∧
      DulacOmin.Named.Names Analytic.realLanguage {w ∈ cut M V γ B δ S | (w.1.1,w.1.2.2) ∈ S}

def LocalAnalytic : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (V : A × Plane → Plane) (a : A) (γ : ℝ → Plane),
    ContinuousOn γ (Icc 0 1) → (∀ s ∈ Icc 0 1, AnalyticAt ℝ V (a,γ s)) →
    V (a,γ 0) ≠ 0 → V (a,γ 1) ≠ 0 →
    Itinerary.Localized V a γ ∧
    (DefMap sourceAtoms (Icc 0 1) γ → ∀ M : Gauge, M.Compatible → ExactLocal M V a γ)

def JointDistance : Prop :=
  ∀ (A Y : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (D : Set A) (p q : A × ℝ → Y),
    Definable sourceAtoms D → Definable sourceAtoms (far Y) →
    DefMap sourceAtoms (D ×ˢ I) p → DefMap sourceAtoms (D ×ˢ I) q →
    (∀ a ∈ D, ContinuousOn (fun t => p (a,t)) I) →
    (∀ a ∈ D, ContinuousOn (fun t => q (a,t)) I) →
    DefMap sourceAtoms D (fun a => distance (fun t => p (a,t)) (fun t => q (a,t)))

theorem planar_frechet : DulacOmin.Named.Minimal Analytic.realLanguage ∧ LocalAnalytic ∧ JointDistance ∧
    Gauge.standard.Compatible ∧ Gauge.euclidean.Compatible := by
  refine ⟨Analytic.planar_analytic.1,?_,?_,Gauge.standard_compatible,Gauge.euclidean_compatible⟩
  · intro A _ _ _ V a γ hc ha hx hy
    refine ⟨analytic_neighborhoods hc ha hx hy,fun hg M hm => ?_⟩
    obtain ⟨B,hB,hb,δ,hδ,hd⟩ := analytic_local hm hg hc ha hx hy
    exact ⟨B,hB,hb,δ,hδ,fun S hS =>
      ⟨DulacOmin.Named.names (hd S hS).1,DulacOmin.Named.names (hd S hS).2⟩⟩
  intro A Y _ _ _ _ _ _ D p q hD hy hp hq pc qc
  exact map_distance source_tests hD hy hp hq pc qc

end Speissegger.Frechet
