module

public import Speissegger.SphereCycles.Detection
public import Speissegger.SphereCycles.Analytic
public import Speissegger.SphereCycles.Loops

@[expose] public section

/-!
# Finite transverse sections and exact oriented neighborhoods on the sphere

One expansion works in every degree, in compact intrinsic analytic
families and along analytic germs at each point of a compact path.
For periodic arcs the reference can consist entirely of zeros.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Space → Space}

def LoopTests (V : A × Space → Space) (B : Set A) :=
  (∀ a ∈ B, ∀ C, Orbit (field V a) C → ∀ x ∈ C,
    ∃ T η, Circuit (field V a) x η T ∧ η '' Icc 0 T = C) ∧
  ∀ (M : Gauge) (g : A → ℝ → Space) (S : Set (A × Space)), Reference B g → Definable sourceAtoms S →
    DulacOmin.Named.Names Analytic.realLanguage (loopArcs M V B g S)

theorem System.loops (h : System V B) : LoopTests V B := by
  refine ⟨fun a ha C hc x hx => hc.circuit (h.tangent a ha) (fun n hn => ?_) hx,
    fun _ _ _ hg hS => DulacOmin.Named.names (h.oriented hg hS)⟩
  rw [← System.eq ha hn]
  exact h.charts.regular _

def IntrinsicDetection : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (V : A × Space → Space) (B : Set A), IsCompact B → Definable sourceAtoms B →
    Intrinsic B V → (∀ a ∈ B, Tangent (field V a)) → Detection V B ∧ LoopTests V B

def PolynomialDetection : Prop :=
  ∀ (d : ℕ), Detection (Poincare.field d) univ ∧ LoopTests (Poincare.field d) univ

def LocalAnalytic : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (V : A × Space → Space) (P : Set A) (a : A) (γ : ℝ → Space) (M : Gauge),
    M.Compatible → Definable sourceAtoms P → (∀ b ∈ P, Tangent (field V b)) → a ∈ P →
    DefMap sourceAtoms (Icc 0 1) γ → ContinuousOn γ (Icc 0 1) → PathAnalytic V a γ →
    V (a,γ 0) ≠ 0 → V (a,γ 1) ≠ 0 →
    ∃ B ∈ 𝓝[P] a, B ⊆ P ∧ Definable sourceAtoms B ∧ ∃ δ > (0:ℝ),
      ∀ S, Definable sourceAtoms S → DulacOmin.Named.Names Analytic.realLanguage (cut M V γ B δ S) ∧
        DulacOmin.Named.Names Analytic.realLanguage {w ∈ cut M V γ B δ S | (w.1.1,w.1.2.2) ∈ S}

theorem spherical_detection : DulacOmin.Named.Minimal Analytic.realLanguage ∧
    IntrinsicDetection ∧ PolynomialDetection ∧ LocalAnalytic ∧
    Gauge.standard.Compatible ∧ Gauge.chordal.Compatible := by
  refine ⟨Analytic.planar_analytic.1,?_,?_,?_,Gauge.standard_compatible,Gauge.chordal_compatible⟩
  · intro A _ _ _ V B hB hb ha ht
    have h := intrinsic_system hB hb ha ht
    exact ⟨h.detect,h.loops⟩
  · intro d
    have h := poincare_system d
    exact ⟨h.detect,h.loops⟩
  intro A _ _ _ V P a γ M hm hp ht ha hg hc hi hx hy
  obtain ⟨B,hB,hs,hb,δ,hδ,hcut⟩ := analytic_local hm hp ht ha hg hc hi hx hy
  exact ⟨B,hB,hs,hb,δ,hδ,fun S hS => ⟨DulacOmin.Named.names (hcut S hS).1,DulacOmin.Named.names (hcut S hS).2⟩⟩

end Speissegger.SphereCycles
