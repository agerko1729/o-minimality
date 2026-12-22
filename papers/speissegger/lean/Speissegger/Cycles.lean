module

public import Speissegger.Cycles.Fixed
public import Speissegger.Cycles.Global
public import Speissegger.Frechet

@[expose] public section

/-!
# Uniform transverse sections, isolated fixed points and oriented loop tests

One o-minimal expansion of the real ordered field works in every
degree and for all compact analytic families. No condition is
placed on the zeros of the limiting field.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {B : Set A} {O : Set Plane}

/-- The finite system of partial scalar functions. The sections meet
every periodic orbit in the given phase domain, each at most once.
The isolated fixed points are exactly the marks of limit cycles. -/
def ScalarDetection (V : A × Plane → Plane) (B : Set A) (O : Set Plane) :=
  ∃ K : Sections V B O, Reports K ∧
    ∀ i, DulacOmin.Named.Names Analytic.realLanguage (K.scalar i) ∧
      (∀ a u v w, (a,u,v) ∈ K.scalar i → (a,u,w) ∈ K.scalar i → v = w) ∧
      (∀ a x y, (a,x) ∈ K.W i → (a,y) ∈ K.W i → ((a,x.1,y.1) ∈ K.scalar i ↔ (a,x,y) ∈ K.graph i)) ∧
      (∀ a u, IsolatedFixed (K.scalar i) a u ↔ ∃ x, (a,x) ∈ K.selected i ∧ x.1 = u)

theorem scalar_detection (h : Detection V B O) (ha : Access V B O) (ho : IsOpen O)
    (hr : ∀ a ∈ B, Represents (field V a) O) (hu : ∀ a ∈ B, Unique (field V a) O) :
    ScalarDetection V B O := by
  obtain ⟨K,hK,hh⟩ := h.scalar ha
  refine ⟨K,hK,fun i => ⟨(hh i).1,(hh i).2.1,(hh i).2.2,fun a u => ?_⟩⟩
  constructor
  · intro hf
    obtain ⟨x,hx,he,_⟩ := (K.scalar_fixed i hr).mp hf.1
    exact ⟨x,(K.selected_iff i ho ha hr hu).mpr ⟨hx,he.symm ▸ hf⟩,he⟩
  rintro ⟨x,hx,rfl⟩
  exact ((K.selected_iff i ho ha hr hu).mp hx).2

theorem polynomial_scalar {d : ℕ} (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V) :
    ScalarDetection V univ univ := by
  have hX (a) : ContDiff ℝ 1 (field V a) :=
    contDiff_iff_contDiffAt.mpr fun z => (hp.analytic a z (mem_univ _)).contDiffAt
  exact scalar_detection (polynomial_detection hp hv) (polynomial_access hp hv) isOpen_univ
    (fun a _ => represents_global (hX a)) (fun a _ => unique_global (hX a).locallyLipschitz)

theorem analytic_scalar (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    ScalarDetection V B (Metric.ball 0 1) := by
  obtain ⟨M⟩ := Recovery.model_exists hB hb ha
  have hX (a) : ContDiff ℝ 1 (field M.G a) :=
    contDiff_iff_contDiffAt.mpr fun z => (M.analytic a z (mem_univ _)).contDiffAt
  exact scalar_detection (analytic_detection hB hb ha) (analytic_access hB hb ha) Metric.isOpen_ball
    (fun a ha => represents_model M.gt (M.eqn a ha) (hX a))
    (fun a ha => unique_model M.gt (M.eqn a ha) (hX a).locallyLipschitz)

def AnalyticDetection : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (V : A × Plane → Plane) (B : Set A),
    IsCompact B → Definable sourceAtoms B → AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1) →
    Detection V B (Metric.ball 0 1) ∧ ScalarDetection V B (Metric.ball 0 1)

def PolynomialDetection : Prop :=
  ∀ (d : ℕ), Detection (coefficientField d) univ univ ∧ ScalarDetection (coefficientField d) univ univ

theorem cycle_detection : DulacOmin.Named.Minimal Analytic.realLanguage ∧
    AnalyticDetection ∧ PolynomialDetection := by
  refine ⟨Analytic.planar_analytic.1,fun _ _ _ _ _ _ hB hb ha =>
    ⟨analytic_detection hB hb ha,analytic_scalar hB hb ha⟩,fun d => ?_⟩
  exact ⟨polynomial_detection (polynomial_coefficientField d) (coefficientField_definable d),
    polynomial_scalar (polynomial_coefficientField d) (coefficientField_definable d)⟩

end Speissegger.Cycles
