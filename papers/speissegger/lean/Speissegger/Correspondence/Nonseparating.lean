module

public import Speissegger.Correspondence.Complement
public import Speissegger.Intrinsic.Chart

/-! # Complements of spherical cells without any closedness assumption -/

@[expose] public section
noncomputable section
open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere


variable {H : Set Space}

theorem charts (q : Space) (hq : q ∈ globe) : Nonempty (Frontier.Chart globe q) := by
  obtain ⟨n,hn,rfl⟩ := exists_frame hq
  let e := Complex.equivRealProdCLM
  have hc : Continuous (paint n) :=
    continuous_iff_continuousAt.mpr fun z => (analytic_paint n z).continuousAt
  refine ⟨⟨fun z => paint n (e z),fun p => e.symm (read n p),
    hc.comp e.continuous, ?_, fun z => (paint_visible hn (e z)).1, ?_, ?_⟩⟩
  · exact fun _ h => (e.symm.continuous.continuousAt.comp (read_continuousAt hn h)).continuousWithinAt
  · intro z
    rw [read_paint hn,e.symm_apply_apply]
  · intro x hx
    rw [e.apply_symm_apply,paint_read hn hx]

theorem nonseparating (h : H ⊆ globe) (hl : Frontier.Logarithms H) :
    IsPreconnected (globe \ H) := Frontier.nonseparating globe_compact h charts hl

theorem line_complement (h : H ⊆ globe) (e : ℝ ≃ₜ H) : IsPreconnected (globe \ H) :=
  nonseparating h (Frontier.logarithms_homeomorph e)

theorem plane_complement (h : H ⊆ globe) (e : Plane ≃ₜ H) : IsPreconnected (globe \ H) :=
  nonseparating h (Frontier.logarithms_homeomorph e)

theorem cell_complement (h : H ⊆ globe)
    (e : H = ∅ ∨ Nonempty (ℝ ≃ₜ H) ∨ Nonempty (Plane ≃ₜ H)) : IsPreconnected (globe \ H) := by
  rcases e with rfl | e | e
  · exact nonseparating h Frontier.logarithms_empty
  · exact line_complement h e.some
  exact plane_complement h e.some

end Speissegger.Sphere
