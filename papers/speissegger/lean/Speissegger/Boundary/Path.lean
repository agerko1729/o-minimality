module

public import Speissegger.Boundary.Time

/-! # The graph on the polynomial slice k = ε² -/

@[expose] public section
noncomputable section
open Set Real
namespace Speissegger.Boundary

set_option autoImplicit false

variable {ε t r δ : ℝ}

theorem close (h : 0 < ε) (h₁ : ε < 1) (hε : 3*ε < r) (ht : t ∈ Icc 0 (time ε)) :
    path ε t ∈ tube r := by
  have hl : 1 ≤ radius ε t := by
    simpa [radius] using (radius_mono h).monotone ht.1
  have hu : radius ε t ≤ size ε := by rw [← at_time h]; exact (radius_mono h).monotone ht.2
  have hb : radius ε t - 1 < 2*ε := by unfold size at hu; nlinarith
  have one (x : ℝ) (hx : |x| ≤ 1) : |radius ε t * x - x| < 2*ε := by
    rw [show radius ε t * x - x = (radius ε t-1)*x by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (sub_nonneg.mpr hl) hx) hb
  refine ⟨cos t,sin t,?_,?_,?_⟩
  · linarith [sin_sq_add_cos_sq t]
  · change |ε + radius ε t * cos t - cos t| < r
    rw [add_sub_assoc]
    have he := abs_add_le ε (radius ε t * cos t - cos t)
    rw [abs_of_pos h] at he
    linarith [one _ (abs_cos_le_one t)]
  change |radius ε t * sin t - sin t| < r
  linarith [one _ (abs_sin_le_one t)]

theorem slice (h : 0 < ε) (hδ : ε < δ) (h₁ : ε < 1) (hr : 3*ε < r) :
    (ε,ε^2) ∈ hits δ r ↔ cos (time ε) = -1 := by
  constructor
  · rintro ⟨_,_,T,hT,γ,hd,_,hx,hy,_⟩
    rw [path_unique hd hx (right_mem_Icc.mpr hT.le)] at hy
    obtain ⟨rfl,hc⟩ := (hit_iff h).mp hy
    exact hc
  intro hc
  refine ⟨⟨h,hδ⟩,⟨sq_pos_of_pos h,?_⟩,time ε,time_pos h,path ε,fun t _ => path_deriv ε t,
    fun t ht => ⟨path_regular ε t,close h h₁ hr ht⟩,path_start ε,(hit_iff h).mpr ⟨rfl,hc⟩,?_⟩
  · change ε^2 < δ
    nlinarith
  rintro t ht ⟨k,hk,he⟩
  exact no_early_hit h hc ht.2 hk.1 he.symm

end Speissegger.Boundary
