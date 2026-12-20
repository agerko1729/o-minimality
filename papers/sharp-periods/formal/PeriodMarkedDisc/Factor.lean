module

public import PeriodMarkedMotion
public import PeriodAdmissibleBetti.Analytic

@[expose] public section

/-!
# A meromorphic unit is an integral power times a local exponential
-/

noncomputable section

namespace SharpPeriods.MarkedDisc

open Set Function Filter MarkedLine MarkedMotion
open RelativeBetti.Monodromy (left punctured parameter translate Lifted periodic)
open scoped Topology
set_option autoImplicit false


structure Factor (f : ℂ → ℂ) where
  order : ℤ
  part : ℂ → ℂ
  holomorphic : AnalyticAt ℂ part 0
  equal : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z=z^order * Complex.exp (part z)

theorem factor {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (hn : ∀ᶠ z in 𝓝[≠] (0:ℂ),f z≠0) : Nonempty (Factor f) := by
  obtain ⟨a,h⟩ := hf
  simp only [sub_zero,smul_eq_mul] at h
  have hv : ¬ ∀ᶠ z in 𝓝 (0:ℂ),z^a * f z=0 := by
    intro hh
    obtain ⟨z,hz,he,hd⟩ := (hn.and ((hh.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
    exact mul_ne_zero (pow_ne_zero _ hd) hz he
  obtain ⟨b,u,hu,ht,he⟩ := h.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hv
  let v := fun z => Complex.log (u 0)+Complex.log (u z/u 0)
  have t : AnalyticAt ℂ v 0 := analyticAt_const.add (hu.div_const.clog (by simp [ht]))
  refine ⟨⟨(b:ℤ)-a,v,t,?_⟩⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hu.continuousAt.eventually_ne ht).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hh ha
  have hn : z≠0 := ha
  simp only [sub_zero,smul_eq_mul] at hz
  dsimp only [v]
  rw [Complex.exp_add,Complex.exp_log ht,Complex.exp_log (div_ne_zero hh ht),
    mul_div_cancel₀ _ ht,zpow_sub₀ hn,zpow_natCast,zpow_natCast,div_mul_eq_mul_div]
  exact (eq_div_iff (pow_ne_zero _ hn)).mpr ((mul_comm _ _).trans hz)

theorem small {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), p z) :
    ∀ᶠ r in atBot,∀ z : punctured r,p z.val :=
  (AdmissibleBetti.small (eventually_nhdsWithin_iff.mp h)).mono (fun _ e z => e z z.property.1)


end SharpPeriods.MarkedDisc
