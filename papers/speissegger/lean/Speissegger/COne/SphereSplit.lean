module

public import Speissegger.COne.Split
public import Speissegger.COne.SphereReturns

@[expose] public section

/-! # Uniform spherical return subdivisions in physical time -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin Speissegger.Sphere

namespace Speissegger.COne.Spherical

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {W : Set (A × Space)}

theorem ProjectedData.split_return (hV : ProjectedData V) (hW : Definable sourceAtoms W) :
    ∃ k, ∀ (a : A) (H : Set Space) (γ : ℝ → Space) (s t : ℝ),
      IsPreconnected (sliceAt W a) → sliceAt W a ⊆ globe → Disjoint H (sliceAt W a) →
      Segment (fun p => V (a,p)) H γ s t → γ s ∈ sliceAt W a → γ t ∈ sliceAt W a →
      ∃ n ∈ globe, pole n ∉ γ '' Icc s t ∧
        Frechet.Split (chartField n (fun p => V (a,p))) (read n ∘ γ) k s t := by
  obtain ⟨k,hk⟩ := global_subsegment_depth source_tests hV.regular hV.defined (painted_definable hW)
  refine ⟨k,fun a H γ s t hc hs hd h hx hy => ?_⟩
  obtain ⟨n,hn,hmiss,hconn⟩ := h.good_frame hc hs
  let S := paint n ⁻¹' sliceAt W a
  let f := read n ∘ γ
  have he (r : ℝ) (hr : r ∈ Icc s t) : paint n (f r) = γ r :=
    paint_read hn ⟨h.surface hr,fun he => hmiss ⟨r,hr,he⟩⟩
  have h₀ : f s ∈ S := by change paint n (f s) ∈ sliceAt W a; rwa [he _ (left_mem_Icc.mpr h.lt.le)]
  have h₁ : f t ∈ S := by change paint n (f t) ∈ sliceAt W a; rwa [he _ (right_mem_Icc.mpr h.lt.le)]
  have hp := hk (a,n) (paint n ⁻¹' H) (paint n ⁻¹' H) f s t s t
  have hr := hV.regular (a,n)
  rw [projected_eq (mem_univ a) hn] at hp hr
  have hd' := hd.preimage (paint n)
  have hseg := read_segment hn (hV.tangent _) h hmiss
  have hchain := hp hconn hd' hseg h₀ h₁ le_rfl le_rfl hd' hseg
  exact ⟨n,hn,hmiss,split_chain hr hseg (Set.disjoint_right.mp hd' h₁) hchain⟩

end Speissegger.COne.Spherical
