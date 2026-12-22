module

public import Speissegger.LimitAnswer
public import Speissegger.PolynomialLimits
public import Speissegger.SphereCycles.Circuit
public import Speissegger.SphereCycles.System

/-! # Uniform oriented limits of actual polynomial periodic orbits -/

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.LimitQuestion
open Question FamilyQuestion

set_option autoImplicit false

lemma circuit_of_orbit (k : ℕ) (a : CycleQuestion.Data k) {C : Set Space} {x : Space}
    (hC : CycleQuestion.Orbit sphere (fun z => CycleQuestion.compactified k (a,z)) C)
    (hx : x ∈ C) :
    ∃ (γ : Path) (T : ℝ), OnCircuit (CycleQuestion.compactified k) univ a γ 0 T ∧
      γ 0 = x ∧ γ T = x ∧ γ '' Icc 0 T = C := by
  let V := CycleQuestion.compactified k
  have h : SphereCycles.System V univ := SphereCycles.poincare_system k
  have hc : SphereCycles.Orbit (SphereCycles.field V a) C := hC
  have hr (n) (hn : n ∈ Sphere.globe) : ContDiff ℝ 1 (Sphere.chartField n (SphereCycles.field V a)) := by
    rw [← SphereCycles.System.eq (mem_univ a) hn]
    exact h.charts.regular (a,n)
  obtain ⟨T,γ,hg,hi⟩ := hc.circuit (h.tangent a (mem_univ a)) hr hx
  have hs := hg.seg
  refine ⟨γ,T,⟨T,le_rfl,hs.lt,le_rfl,hg.start.trans hg.stop.symm,mem_univ _,
    hs.lt,hs.deriv,hs.regular,?_,fun _ ht => hs.surface ht⟩,hg.start,hg.stop,hi⟩
  intro t ht
  refine ⟨mem_univ _,?_⟩
  rw [hg.start]
  exact hs.inside t ht

theorem polynomial_limits (U : Set (ℝ → ℝ)) : PolynomialLimits (expanded U) := by
  intro k
  let V := CycleQuestion.compactified k
  have h : SphereCycles.System V univ := SphereCycles.poincare_system k
  have hp : COne.Spherical.ProjectedData ((univ : Set (CycleQuestion.Data k × Space)).indicator V) := by
    rw [indicator_univ]
    exact ⟨fun a => h.tangent a (mem_univ a),h.charts.named,
      fun a z _ => (h.charts.regular a).contDiffAt,h.charts.mono⟩
  have hl : CircuitLimits (expanded U) V univ := circuit_limits hp
  refine ⟨hl,?_⟩
  obtain ⟨K,hK,hg⟩ := hl
  refine ⟨K,hK,fun a C x hC hx => ?_⟩
  choose γ T hT using fun j => circuit_of_orbit k (a j) (hC j) (hx j)
  exact ⟨γ,T,hT,hg a γ (fun _ => 0) T (fun j => (hT j).1)⟩

end Speissegger.LimitQuestion
