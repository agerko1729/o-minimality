module

public import Speissegger.FamilyAnswer.Language
public import Speissegger.Frechet
public import Speissegger.Recovery.SphereSegment

@[expose] public section

/-! # Checking the literal trajectories and time changes -/

noncomputable section
open Set Topology DulacOmin
namespace Speissegger.FamilyQuestion
open Question

set_option autoImplicit false

variable {A : Type}

theorem plane_graph (V : A × Plane → Plane) (W H : Set (A × Plane)) :
    marked V W H univ = Returns.markedReturns V W H := by
  ext w
  constructor
  · rintro ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,_⟩,hx,hy,hz⟩
    exact ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi⟩,hx,hy,hz⟩
  rintro ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi⟩,hx,hy,hz⟩
  exact ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,fun _ _ => mem_univ _⟩,hx,hy,hz⟩

theorem sphere_graph (V : A × Space → Space) (W H : Set (A × Space)) :
    marked V W H sphere = Sphere.markedReturns V W H := by
  ext w
  constructor
  · rintro ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,hc⟩,hx,hy,hz⟩
    exact ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,hc⟩,hx,hy,hz⟩
  rintro ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,hc⟩,hx,hy,hz⟩
  exact ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,hc⟩,hx,hy,hz⟩

theorem follows_iff (γ η : ℝ → Plane) (T ε : ℝ) :
    follows γ η T ε ↔ Frechet.Close Frechet.Gauge.euclidean γ η 0 1 0 T ε := by
  simp only [follows,distance,Frechet.Close,Frechet.Gauge.euclidean_dist]

theorem transition_graph (V : A × Plane → Plane) (γ : ℝ → Plane) (B : Set A)
    (δ : ℝ) (Y : Set (A × Plane)) :
    transitions V γ B δ Y = Frechet.cut Frechet.Gauge.euclidean V γ B δ Y := by
  ext w
  constructor
  · rintro ⟨hb,hl,hu,T,η,⟨ht,hd,hn,hi,_⟩,hx,hy,hc⟩
    exact ⟨hb,⟨hl,hu⟩,T,η,⟨ht,hd,hn,fun _ _ => mem_univ _⟩,hx,hy,hi,
      (follows_iff ..).mp hc⟩
  rintro ⟨hb,⟨hl,hu⟩,T,η,⟨ht,hd,hn,_⟩,hx,hy,hi,hc⟩
  exact ⟨hb,hl,hu,T,η,⟨ht,hd,hn,hi,fun _ _ => mem_univ _⟩,hx,hy,(follows_iff ..).mpr hc⟩

theorem polynomial_eq (k : ℕ) : polynomial k = coefficientField k := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {U : Set (ℝ → ℝ)}

theorem both {V : A × E → E} {W H : Set (A × E)} {C : Set E}
    (h : Definable sourceAtoms (marked V W H C)) :
    Names (expanded U) (ends V W H C) ∧ Names (expanded U) (marked V W H C) := by
  refine ⟨names ?_,names h⟩
  let p := ContinuousLinearMap.fst ℝ (A × E × E) E
  have he : ends V W H C = p '' marked V W H C := by
    ext w
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨(w,z),hz,rfl⟩
    rintro ⟨⟨w,z⟩,hz,rfl⟩
    exact ⟨z,hz⟩
  rw [he]
  exact h.image p

theorem local_analytic (hL : Interprets sourceAtoms (expanded U))
    {V : A × Plane → Plane} {a : A} {γ : ℝ → Plane}
    (hg : Given (expanded U) (graph (Icc 0 1) γ)) (hc : ContinuousOn γ (Icc 0 1))
    (ha : ∀ s ∈ Icc 0 1, AnalyticAt ℝ V (a,γ s)) (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) :
    LocalTransitions (expanded U) V a γ := by
  obtain ⟨B,hB,hb,δ,hδ,hd⟩ := Frechet.analytic_local Frechet.Gauge.euclidean_compatible
    (hg.definable hL) hc ha hx hy
  refine ⟨B,hB,names hb,δ,hδ,fun Y hY => ?_⟩
  rw [transition_graph]
  obtain ⟨h₁,h₂⟩ := hd Y (hY.definable hL)
  exact ⟨names h₁,names h₂⟩

theorem polynomial_returns (hL : Interprets sourceAtoms (expanded U)) (k : ℕ) :
    FirstReturns (expanded U) univ (polynomial k) univ := by
  intro W H hW hH _ hc hd
  apply both
  rw [plane_graph,inter_univ,inter_univ,polynomial_eq]
  exact (common_expansion.firstReturns (polynomial_coefficientField k) (coefficientField_definable k)
    (hW.definable hL) (hH.definable hL) hc hd).2

end Speissegger.FamilyQuestion
