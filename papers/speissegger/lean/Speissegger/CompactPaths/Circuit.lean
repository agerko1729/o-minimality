module

public import Speissegger.CompactPaths.Returns
public import Speissegger.COne.Pullback
public import Speissegger.LimitQuestion

/-! # Variable base points and subarcs of a least-period circuit -/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.CompactPaths
open Question COne.Spherical FamilyQuestion

set_option autoImplicit false

variable {A : Type} {V : A × Space → Space} {D : Set (A × Space)}
  {a : A} {γ : Path} {s t : ℝ}

theorem circuit (h : LimitQuestion.OnCircuit V D a γ s t) :
    ∃ T, 0 ≤ s ∧ s < t ∧ t ≤ T ∧ γ T = γ 0 ∧
      Sphere.Segment (fun z => D.indicator V (a,z)) ({γ 0}ᶜ) γ 0 T := by
  obtain ⟨T,hs,hst,ht,he,h₀,hT,hd,hn,hm,hc⟩ := h
  have hx (r) (hr : r ∈ Icc 0 T) : (a,γ r) ∈ D := by
    rcases hr.1.eq_or_lt with rfl | hl
    · exact h₀
    rcases hr.2.eq_or_lt with h | hu
    · rw [h,← he]
      exact h₀
    exact (hm r ⟨hl,hu⟩).1
  have hy (r) (hr : r ∈ Icc 0 T) : D.indicator V (a,γ r) = V (a,γ r) :=
    indicator_of_mem (hx r hr) V
  refine ⟨T,hs,hst,ht,he.symm,hT,fun r hr => (hd r hr).congr_deriv (hy r hr).symm,
    ?_,fun r hr => (hm r hr).2,?_⟩
  · intro r hr
    change D.indicator V (a,γ r) ≠ 0
    rw [hy r hr]
    exact hn r hr
  exact fun r hr => hc r hr

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem parameterize (hV : ProjectedData (D.indicator V)) :
    ∃ (Q : Profiles) (K : ℝ), 0 < K ∧ ∀ (a : A) (γ : Path) (s t : ℝ),
      LimitQuestion.OnCircuit V D a γ s t → Q.Describes K γ s t ∧
        ContinuousOn γ (Icc s t) ∧ MapsTo γ (Icc s t) sphere := by
  let W : Set ((A × Space) × Space) := {w | w.2 = w.1.2}
  have hw : Definable sourceAtoms W := Frechet.def_eq DefMap.var.snd DefMap.var.fst.snd
  have hd := hV.pull (DefMap.var (T := sourceAtoms) (X := A × Space)).fst
  obtain ⟨Q,K,hK,h⟩ := spherical_returns hd hw
  refine ⟨Q,K,hK,?_⟩
  intro a γ s t hγ
  obtain ⟨T,hs,hst,ht,he,hc⟩ := circuit hγ
  have hp : γ 0 ∈ sphere := hc.surface (left_mem_Icc.mpr hc.lt.le)
  have hw' : sliceAt W (a,γ 0) = {γ 0} := rfl
  have hh := h (a,γ 0) ({γ 0}ᶜ) γ 0 T s t
  rw [hw'] at hh
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  exact ⟨hh isPreconnected_singleton (singleton_subset_iff.mpr hp) disjoint_compl_left
    hc rfl he hs hst ht,fun r hr => (hc.deriv r (hsub hr)).continuousAt.continuousWithinAt,
    fun _ hr => hc.surface (hsub hr)⟩

end Speissegger.CompactPaths
