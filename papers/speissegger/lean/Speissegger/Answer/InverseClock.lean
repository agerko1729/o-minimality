module

public import Speissegger.Answer.ClockImage
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Positive derivatives and the inverse time parametrization -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {a b : Option ℝ} {φ s : ℝ → ℝ}

theorem inverse_clock (hi : (times a b).Nonempty) (hs : ∀ t ∈ times a b, 0 < s t)
    (hd : ∀ t ∈ times a b, HasDerivAt φ (s t) t) :
    ∃ (c d : Option ℝ) (ψ : ℝ → ℝ), (times c d).Nonempty ∧ MapsTo ψ (times c d) (times a b) ∧
      (∀ t ∈ times c d, HasDerivAt ψ (s (ψ t))⁻¹ t) ∧
      Tendsto ψ (leftEnd c) (leftEnd a) ∧ Tendsto ψ (rightEnd d) (rightEnd b) := by
  classical
  let I := times a b
  have hC : ContinuousOn φ I := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hm : StrictMonoOn φ I := by
    apply strictMonoOn_of_deriv_pos (times_ordered _ _).convex hC
    intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact hs t (interior_subset ht)
  obtain ⟨c,d,hJ⟩ := clock_image hi hm hC
  let J := times c d
  let ψ := fun t => if h : t ∈ φ '' I then h.choose else 0
  have hψ (t : ℝ) (ht : t ∈ J) : ψ t ∈ I ∧ φ (ψ t) = t := by
    have hu : t ∈ φ '' I := hJ.symm ▸ ht
    rw [show ψ t = hu.choose from dite_eq_left hu]
    exact hu.choose_spec
  have hφ (t : ℝ) (ht : t ∈ I) : φ t ∈ J := by
    change φ t ∈ times c d
    rw [← hJ]
    exact mem_image_of_mem φ ht
  have lt {t x : ℝ} (ht : t ∈ I) (hx : x ∈ J) : t < ψ x ↔ φ t < x := by
    rw [← hm.lt_iff_lt ht (hψ x hx).1,(hψ x hx).2]
  have gt {t x : ℝ} (ht : t ∈ I) (hx : x ∈ J) : ψ x < t ↔ x < φ t := by
    rw [← hm.lt_iff_lt (hψ x hx).1 ht,(hψ x hx).2]
  have hc (x) (hx : x ∈ J) : ContinuousAt ψ x := by
    have ho := (times_open c d).mem_nhds hx
    apply tendsto_order.mpr
    constructor
    · intro l hl
      obtain ⟨t,ht,hl,ht'⟩ := below_time (hψ x hx).1 hl
      filter_upwards [ho,lt_mem_nhds ((lt ht hx).mp ht')] with y hy hk
      exact hl.trans ((lt ht hy).mpr hk)
    intro r hr
    obtain ⟨t,ht,ht',hr⟩ := above_time (hψ x hx).1 hr
    filter_upwards [ho,gt_mem_nhds ((gt ht hx).mp ht')] with y hy hk
    exact ((gt ht hy).mpr hk).trans hr
  refine ⟨c,d,ψ,hJ ▸ hi.image φ,fun _ h => (hψ _ h).1,?_,?_,?_⟩
  · intro x hx
    exact (hd _ (hψ x hx).1).of_local_left_inverse (hc x hx) (hs _ (hψ x hx).1).ne'
      (eventually_of_mem ((times_open c d).mem_nhds hx) fun t ht => (hψ t ht).2)
  · intro U hU
    obtain ⟨t,ht,hu⟩ := left_tail hi hU
    change ψ ⁻¹' U ∈ leftEnd c
    refine mem_of_superset (left_before (hφ t ht)) fun r hr => ?_
    have hj := before_sub (hφ t ht) hr
    exact hu ⟨(hψ r hj).1.1,(gt ht hj).mpr hr.2⟩
  intro U hU
  obtain ⟨t,ht,hu⟩ := right_tail hi hU
  change ψ ⁻¹' U ∈ rightEnd d
  refine mem_of_superset (right_after (hφ t ht)) fun r hr => ?_
  have hj := after_sub (hφ t ht) hr
  exact hu ⟨(lt ht hj).mpr hr.1,(hψ r hj).1.2⟩

end Speissegger.Question
