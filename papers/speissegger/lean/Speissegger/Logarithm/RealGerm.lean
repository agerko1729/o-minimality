module

public import Speissegger.Logarithm.Leading

/-! # Positivity and real analyticity from the complex expansion -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question

set_option autoImplicit false

variable {s : DulacSeries} {G : ℂ → ℂ} {C : ℝ} {f : ℝ → ℝ}

lemma ray_towards (hc : 0 < C) : Tendsto (fun t : ℝ => (t:ℂ)) atTop (towards C) := by
  obtain ⟨D,hD⟩ := Regular.quadratic_inner C hc
  rw [← quadratic_eq] at hD
  intro U hU
  obtain ⟨R,hR⟩ := towards_test.mp hU
  change ∀ᶠ t : ℝ in atTop, (t:ℂ) ∈ U
  filter_upwards [eventually_ge_atTop R,eventually_gt_atTop D,eventually_gt_atTop (0:ℝ)] with t ht hd hp
  exact hR _ (hD (Regular.real_region hp hd)) ht

lemma Expansion.ray_analytic (h : Expansion f C G s) :
    ∀ᶠ t : ℝ in atTop, AnalyticAt ℝ (fun u => f (Real.exp (-u))) t := by
  obtain ⟨D,hD⟩ := Regular.quadratic_inner C h.1
  rw [← quadratic_eq] at hD
  have hg := (h.2.1.mono hD).analyticOnNhd (region_open D 1)
  obtain ⟨M,hM⟩ := eventually_atTop.mp h.2.2.1
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop D,eventually_gt_atTop M] with t ht hd hm
  have ha : AnalyticAt ℝ G (t:ℂ) := (hg _ (Regular.real_region ht hd)).restrictScalars
  have hh : AnalyticAt ℝ (fun u : ℝ => (G u).re) t :=
    (Complex.reCLM.analyticAt _).comp (ha.comp_of_eq (Complex.ofRealCLM.analyticAt t) rfl)
  refine hh.congr ?_
  filter_upwards [Ioi_mem_nhds hm] with u hu
  simp only [hM u hu.le,Complex.ofReal_re]

lemma Expansion.real_factor (h : Expansion f C G s) :
    (fun t => f (Real.exp (-t))) =ᶠ[atTop]
      (fun t : ℝ => (normalized s G t).re * Real.exp (-s.exponent 0*t)) := by
  filter_upwards [h.2.2.1] with t ht
  have he := (leading_factor s G t).symm.trans ht
  rw [← Complex.ofReal_mul,← Complex.ofReal_neg,← Complex.ofReal_exp] at he
  simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,neg_mul]
    using (congrArg Complex.re he).symm

lemma Expansion.ray_value (h : Expansion f C G s) :
    Tendsto (fun t => f (Real.exp (-t))) atTop (𝓝 0) ∧ ∀ᶠ t : ℝ in atTop, 0 < f (Real.exp (-t)) := by
  obtain ⟨c,hc,hs⟩ := s.leading
  have ht : Tendsto (fun t : ℝ => (normalized s G t).re) atTop (𝓝 c) :=
    Complex.continuous_re.continuousAt.tendsto.comp ((h.leading_limit hs).comp (ray_towards h.1))
  have he : Tendsto (fun t : ℝ => Real.exp (-s.exponent 0*t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr s.positive))
  constructor
  · simpa only [mul_zero] using (ht.mul he).congr' h.real_factor.symm
  filter_upwards [ht.eventually (lt_mem_nhds hc),h.real_factor] with t hpos hi
  exact hi.symm ▸ mul_pos hpos (Real.exp_pos _)

lemma Expansion.real_germ (h : Expansion f C G s) :
    ∃ ε > 0, AnalyticOnNhd ℝ f (Ioo 0 ε) ∧ MapsTo f (Ioo 0 ε) (Ioo 0 1) ∧
      Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hr : Tendsto (fun x => - Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  obtain ⟨hh,hp⟩ := h.ray_value
  have hv : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    apply (hh.comp hr).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [Function.comp_apply,neg_neg,Real.exp_log hx]
  have hs : ∀ᶠ x in 𝓝[>] (0:ℝ), AnalyticAt ℝ f x ∧ f x ∈ Ioo 0 1 := by
    filter_upwards [self_mem_nhdsWithin,hr.eventually h.ray_analytic,hr.eventually hp,
      hv.eventually (gt_mem_nhds zero_lt_one)] with x hx ha h₁ h₂
    have h₀ : 0 < x := hx
    refine ⟨?_,by simpa only [neg_neg,Real.exp_log h₀] using h₁,h₂⟩
    refine (ha.comp_of_eq (analyticAt_log h₀).neg rfl).congr ?_
    filter_upwards [Ioi_mem_nhds h₀] with y hy
    simp only [Function.comp_apply,Pi.neg_apply,neg_neg,Real.exp_log hy]
  obtain ⟨ε,hε,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  exact ⟨ε,hε,fun _ hx => (hg hx).1,fun _ hx => (hg hx).2,hv⟩

end Speissegger.Question
