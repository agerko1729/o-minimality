module

public import Speissegger.FamilyAnswer.SurfaceGraphs
public import Speissegger.FamilyAnswer
public import Speissegger.SphereCycles.System

/-! # Relative endpoint neighborhoods and the joint local graphs -/

@[expose] public section
noncomputable section
open Set Filter Topology DulacOmin
namespace Speissegger.SurfaceQuestion
open Question FamilyQuestion

set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] {U : Set (ℝ → ℝ)}

omit [NormedSpace ℝ E] [NormedSpace ℝ A] in
lemma endpoint.regular {V : A × E → E} {D : Set (A × E)} {M : Set E} {P : Set A} {w : A × E}
    (h : endpoint V D M P w) : COne.RegularEndpoint (P ×ˢ M) D V w :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

variable [FiniteDimensional ℝ A]

theorem plane (hL : Interprets sourceAtoms (expanded U)) {V : A × Plane → Plane} {D : Set (A × Plane)}
    (hv : Given restrictedField (graph D V)) (hr : Planar D V) : Local (expanded U) V D univ distance := by
  intro P a γ hP _ hg hc _ hx hy
  have he : P ×ˢ (univ : Set Plane) = Prod.fst ⁻¹' P := by ext; simp
  have h₀ := hx.regular
  have h₁ := hy.regular
  rw [he] at h₀ h₁
  obtain ⟨B,hB,hs,hb,δ,hδ,h⟩ := COne.Planar.local_cuts hv.global hr (hP.definable hL)
    Frechet.Gauge.euclidean_compatible (hg.definable hL) hc h₀ h₁
  refine ⟨B,hB,hs,names hb,δ,hδ,fun Y hY => ?_⟩
  rw [SurfaceQuestion.plane_graph]
  obtain ⟨h₁,h₂⟩ := h Y (hY.definable hL)
  exact ⟨names h₁,names h₂⟩

theorem spherical (hL : Interprets sourceAtoms (expanded U)) {V : A × Space → Space} {D : Set (A × Space)}
    (hv : COne.Spherical.ProjectedData (D.indicator V)) :
    Local (expanded U) V D sphere CycleQuestion.chord := by
  intro P a γ hP _ hg hc hs hx hy
  obtain ⟨B,hB,hu,hb,δ,hδ,h⟩ := SphereCycles.local_projected hv SphereCycles.Gauge.chordal_compatible
    (hP.definable hL) (hg.definable hL) hc hs hx.regular.continuous hy.regular.continuous
    hx.regular.regular hy.regular.regular
  refine ⟨B,hB,hu,names hb,δ,hδ,fun Y hY => ?_⟩
  rw [SurfaceQuestion.sphere_graph]
  obtain ⟨h₁,h₂⟩ := h Y (hY.definable hL)
  exact ⟨names h₁,names h₂⟩

theorem coefficients (k : ℕ) : COne.Spherical.ProjectedData (CycleQuestion.compactified k) := by
  have h : SphereCycles.System (CycleQuestion.compactified k) univ := SphereCycles.poincare_system k
  exact ⟨fun a => h.tangent a (mem_univ a),h.charts.named,
    fun a z _ => (h.charts.regular a).contDiffAt,h.charts.mono⟩

theorem routes (hL : Interprets sourceAtoms (expanded U)) : Routes (expanded U) := by
  refine ⟨?_,?_⟩
  · intro A _ _ _
    refine ⟨fun _ _ hv hr => plane hL hv hr,fun V D hv hr => spherical hL ?_⟩
    exact COne.Spherical.projected_data Subanalytic.Phase.coverage hv.global ⟨hr.1,hr.2.1,hr.2.2⟩
  intro k
  have h := coefficients k
  refine ⟨spherical hL (by rw [indicator_univ]; exact h),?_⟩
  intro W H hW hH hs hc hd
  apply both
  rw [inter_univ,inter_univ,FamilyQuestion.sphere_graph]
  exact h.marks (hW.definable hL) (hH.definable hL) hs hc hd

end Speissegger.SurfaceQuestion
