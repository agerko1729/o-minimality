module

public import Speissegger.Example.Question
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Flatness and failure of analytic extension of the right-hand germ -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Example
open Question
set_option autoImplicit false


theorem transit_formula {t : ℝ} (h : 0 < t) : transit t = Real.exp (1-1/t) :=
  ite_eq_right h.not_ge

theorem transit_pos {t : ℝ} (h : 0 < t) : 0 < transit t := by
  rw [transit_formula h]
  exact Real.exp_pos _

theorem transit_unit {t : ℝ} (h : t ∈ unit) : transit t ∈ unit := by
  refine ⟨transit_pos h.1,?_⟩
  rw [transit_formula h.1,Real.exp_lt_one_iff,sub_neg]
  exact (lt_div_iff₀ h.1).mpr (by simpa only [one_mul] using h.2)

theorem transit_mul (t : ℝ) : transit t = Real.exp 1 * expNegInvGlue t := by
  unfold transit expNegInvGlue
  by_cases ht : t ≤ 0
  · simp [ht]
  simp [ht,sub_eq_add_neg,Real.exp_add,one_div]

theorem flat (n : ℕ) : Tendsto (fun t => transit t / t^n) (𝓝[>] 0) (𝓝 0) := by
  have hp := expNegInvGlue.tendsto_polynomial_inv_mul_zero ((Polynomial.X : Polynomial ℝ)^n)
  have he : Tendsto (fun t => Real.exp 1 * (t⁻¹^n * expNegInvGlue t)) (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [Polynomial.eval_pow,Polynomial.eval_X,mul_zero] using hp.const_mul (Real.exp 1)
  have hh : (fun t => transit t / t^n) = fun t => Real.exp 1 * (t⁻¹^n * expNegInvGlue t) := by
    funext t
    rw [transit_mul,inv_pow,div_eq_mul_inv]
    ac_rfl
  rw [hh]
  exact he.mono_left nhdsWithin_le_nhds

theorem transit_limit : Tendsto transit (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [pow_zero,div_one] using flat 0
  exact eventually_of_mem self_mem_nhdsWithin fun _ ht => transit_pos ht

theorem no_extension : ¬∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧ g =ᶠ[𝓝[>] 0] transit := by
  rintro ⟨g,hg,he⟩
  have hs : ¬∀ᶠ t in 𝓝 (0:ℝ), g t = 0 := by
    intro hn
    have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), False := by
      filter_upwards [he,hn.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he hn ht
      exact (transit_pos ht).ne' (he.symm.trans hn)
    exact hh.exists.choose_spec
  obtain ⟨n,h,ha,hn,hh⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hs
  have hu : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    refine (flat n).congr' ?_
    filter_upwards [he,hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t he hh ht
    rw [← he,hh,sub_zero,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero n (show 0 < t from ht).ne')]
  exact hn (tendsto_nhds_unique (ha.continuousAt.mono_left nhdsWithin_le_nhds) hu)

end Speissegger.Example
