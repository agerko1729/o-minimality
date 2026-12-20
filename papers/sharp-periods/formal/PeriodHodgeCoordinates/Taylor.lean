module

public import PeriodHodgeCoordinates.Orders

@[expose] public section

/-!
# Analytic order estimates and their leading homogeneous terms
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions
variable {n : ℕ}

open Asymptotics

def Jet (k : ℕ) (f : V n → ℂ) := f =O[𝓝 0] fun y => ‖y‖^k

namespace Jet
variable {f g : V n → ℂ} {k l : ℕ}

theorem bounded (h : ContinuousAt f 0) : Jet 0 f := by
  simpa only [Jet,pow_zero] using h.isBigO (F := ℝ)

theorem first (h : AnalyticAt ℂ f 0) (he : f 0 = 0) : Jet 1 f := by
  have hv := h.differentiableAt.hasFDerivAt.isBigO_sub
  simpa only [Jet,he,sub_zero,pow_one] using hv.norm_right

theorem lower (h : Jet (k+1) f) : Jet k f := by
  have hv := (continuous_norm.continuousAt (x := (0 : V n))).isBigO (F := ℝ)
  apply h.trans
  simpa only [pow_succ,mul_one] using (isBigO_refl (fun y : V n => ‖y‖^k) (𝓝 0)).mul hv

theorem multiply (h : Jet k f) (g' : Jet l g) : Jet (k+l) (fun y => f y * g y) := by
  simpa only [Jet,pow_add] using h.mul g'

theorem formal {p : Poly n} (hp : Form k p) (h : Jet (k+1) (fun y => MvPolynomial.eval y p)) : p = 0 := by
  obtain ⟨c,hc⟩ := h.bound
  apply MvPolynomial.funext
  intro y
  rw [map_zero,← norm_le_zero_iff]
  have ht : Tendsto (fun z : ℂ => z • y) (𝓝[≠] 0) (𝓝 0) := by
    have he : Continuous (fun z : ℂ => z • y) := continuous_id.smul continuous_const
    simpa using (he.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hv : Tendsto (fun z : ℂ => c * ‖z‖ * ‖y‖^(k+1)) (𝓝[≠] 0) (𝓝 0) := by
    have hu : Continuous (fun z : ℂ => c * ‖z‖ * ‖y‖^(k+1)) := by fun_prop
    simpa using (hu.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  apply ge_of_tendsto hv
  filter_upwards [ht.eventually hc,self_mem_nhdsWithin] with z hz hn
  have hu := pow_pos (norm_pos_iff.mpr (show z ≠ 0 from hn)) k
  apply le_of_mul_le_mul_left _ hu
  rw [hp,norm_mul,norm_pow,Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_smul,mul_pow,pow_succ] at hz
  convert hz using 1
  ring

end Jet

end SharpPeriods.HodgeCoordinates
