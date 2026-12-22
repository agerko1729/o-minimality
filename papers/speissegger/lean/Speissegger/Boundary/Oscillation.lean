module

public import Speissegger.Boundary.Path

/-! # The first-hit test changes truth value arbitrarily close to zero -/

@[expose] public section
noncomputable section
open Set Real
namespace Speissegger.Boundary

set_option autoImplicit false

variable {v M ε r δ : ℝ}

lemma time_cont (h : 0 < ε) : ContinuousAt time ε := by
  have hb : ContinuousAt size ε := by unfold size; fun_prop
  exact (hb.log (zero_lt_one.trans (size_large h)).ne').div
    (continuousAt_id.pow 2) (pow_ne_zero _ h.ne')

theorem time_large (h : 0 < ε) (h₁ : ε ≤ 1) : 1 ≤ 3*ε*time ε := by
  have hb : 0 < size ε := zero_lt_one.trans (size_large h)
  have hu : size ε ≤ 3 := by unfold size; nlinarith
  have hl : 1 - (size ε)⁻¹ ≤ log (size ε) := one_sub_inv_le_log_of_pos hb
  have he := mul_le_mul_of_nonneg_left hl hb.le
  rw [mul_sub,mul_one,mul_inv_cancel₀ hb.ne'] at he
  have hg := mul_le_mul_of_nonneg_right hu (log_pos (size_large h)).le
  have hsize : ε ≤ size ε - 1 := by unfold size; nlinarith
  have ht : time ε * ε^2 = log (size ε) := div_mul_cancel₀ _ (pow_ne_zero _ h.ne')
  apply le_of_mul_le_mul_left _ h
  nlinarith only [he,hg,hsize,ht]

lemma exists_time (hv : 0 < v) (hv₁ : v ≤ 1) (hM : time v < M) :
    ∃ ε ∈ Ioo 0 v, time ε = M := by
  have hMp : 0 < M := (time_pos hv).trans hM
  let a := min (v/2) (1/(4*M))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have hav : a < v := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ham : a * (4*M) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hta : M < time a := by
    have hb := time_large ha (hav.le.trans hv₁)
    by_contra! he
    have hh := mul_le_mul_of_nonneg_left he ha.le
    nlinarith
  have hc : ContinuousOn time (Icc a v) :=
    fun _ hx => (time_cont (ha.trans_le hx.1)).continuousWithinAt
  obtain ⟨ε,hε,he⟩ := intermediate_value_Ioo' hav.le hc ⟨hM,hta⟩
  exact ⟨ε,⟨ha.trans hε.1,hε.2⟩,he⟩

theorem switches (hv : 0 < v) (hδ : 0 < δ) (hr : 0 < r) :
    ∃ x ∈ Ioo 0 v, ∃ y ∈ Ioo 0 v, (x,x^2) ∈ hits δ r ∧ (y,y^2) ∉ hits δ r := by
  let a := min (min v δ) (min 1 (r/3))
  have ha : 0 < a := lt_min (lt_min hv hδ) (lt_min zero_lt_one (by positivity))
  have av : a ≤ v := (min_le_left _ _).trans (min_le_left _ _)
  have ad : a ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have au : a ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ar : a ≤ r/3 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n,hn⟩ := exists_nat_gt (time a)
  have ht : time a < (n:ℝ)*(2*π) := by
    nlinarith [two_le_pi,Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨x,hx,ex⟩ := exists_time ha au (show time a < (n:ℝ)*(2*π)+π by linarith [pi_pos])
  obtain ⟨y,hy,ey⟩ := exists_time ha au ht
  refine ⟨x,⟨hx.1,hx.2.trans_le av⟩,y,⟨hy.1,hy.2.trans_le av⟩,?_,?_⟩
  · rw [slice hx.1 (hx.2.trans_le ad) (hx.2.trans_le au) (by linarith [hx.2]),ex]
    exact cos_nat_mul_two_pi_add_pi n
  rw [slice hy.1 (hy.2.trans_le ad) (hy.2.trans_le au) (by linarith [hy.2]),ey,cos_nat_mul_two_pi]
  norm_num

end Speissegger.Boundary
