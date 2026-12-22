module

public import Speissegger.Resonant.Question
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The logarithmic obstruction to an analytic extension at zero -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Resonant
open Question
set_option autoImplicit false


def denom (t : ℝ) := 1-t*Real.log t

theorem denom_one {t : ℝ} (h : t ∈ unit) : 1 ≤ denom t := by
  unfold denom
  linarith [mul_nonpos_of_nonneg_of_nonpos h.1.le (Real.log_neg h.1 h.2).le]

theorem transit_unit {t : ℝ} (h : t ∈ unit) : transit t ∈ unit := by
  have hd := denom_one h
  have hp := zero_lt_one.trans_le hd
  exact ⟨div_pos h.1 hp,(div_lt_one hp).mpr (h.2.trans_le hd)⟩

theorem denom_limit : Tendsto denom (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous denom := continuous_const.sub Real.continuous_mul_log
  have he : denom 0 = 1 := by simp [denom]
  rw [← he]
  exact h.continuousAt.continuousWithinAt

theorem transit_limit : Tendsto transit (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h : Tendsto (fun t : ℝ => t / denom t) (𝓝[>] 0) (𝓝 (0/1)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).div denom_limit one_ne_zero
    rw [zero_div] at h
    exact h
  exact eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ ht => (transit_unit ht).1

private lemma divide {g : ℝ → ℝ} (h : AnalyticAt ℝ g 0) (hz : g 0 = 0) :
    ∃ w : ℝ → ℝ, AnalyticAt ℝ w 0 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), g t = t*w t := by
  obtain ⟨w,ha,he⟩ := h.exists_eventuallyEq_sum_add_pow_mul 1
  refine ⟨w,ha,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simpa [hz] using ht

theorem no_extension : ¬∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g =ᶠ[𝓝[>] 0] transit := by
  rintro ⟨g,hg,he⟩
  have hz : g 0 = 0 := tendsto_nhds_unique
    (hg.continuousAt.mono_left nhdsWithin_le_nhds)
    ((transit_limit.mono_right nhdsWithin_le_nhds).congr' he.symm)
  obtain ⟨w,hw,hgw⟩ := divide hg hz
  have hwD : ∀ᶠ t in 𝓝[>] (0:ℝ), w t * denom t = 1 := by
    filter_upwards [he,hgw,Ioo_mem_nhdsGT zero_lt_one] with t he hgw ht
    have hD := (zero_lt_one.trans_le (denom_one ht)).ne'
    have hh : t*w t = t / denom t := hgw.symm.trans he
    apply mul_left_cancel₀ ht.1.ne'
    rw [← mul_assoc,hh,div_mul_cancel₀ _ hD,mul_one]
  have hw₀ : w 0 * 1 = 1 := tendsto_nhds_unique
    ((hw.continuousAt.mono_left nhdsWithin_le_nhds).mul denom_limit)
    (tendsto_const_nhds.congr' (hwD.mono fun _ h => h.symm))
  have h1 : w 0 - 1 = 0 := by linarith
  obtain ⟨v,hv,hwv⟩ := divide (g := fun t => w t - 1) (hw.sub analyticAt_const) h1
  have hlog : Tendsto Real.log (𝓝[>] 0) (𝓝 (v 0 * 1)) := by
    refine ((hv.continuousAt.mono_left nhdsWithin_le_nhds).mul denom_limit).congr' ?_
    filter_upwards [hwD,hwv,self_mem_nhdsWithin] with t hd he ht
    apply mul_left_cancel₀ (show 0 < t from ht).ne'
    rw [← mul_assoc,← he,sub_mul,hd,one_mul,denom]
    ring
  exact not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ hlog

end Speissegger.Resonant
