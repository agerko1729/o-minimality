module

public import PeriodCurveComparison.Center

@[expose] public section

/-!
# Rational approximation of a kernel concentrating on a single path
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Spike

def weight (d : ℝ) (z : ℂ) := (d:ℂ) / ((d:ℂ)^2 + z^2)

end Spike

namespace Ladder
open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s)
variable (j : Index s)

def spike (d : ℝ) (z : ℂ) := Spike.weight d (parameter C j z)

theorem factor (d : ℝ) (z : ℂ) :
    (pole C j d-z)*(pole C j (-d)-z) =
      (base C true)^2*((d:ℂ)^2+(parameter C j z)^2) := by
  rw [pole_eq,pole_eq,parameter,Complex.ofReal_neg]
  field_simp [speed_ne C]
  ring_nf
  simp [Complex.I_sq]

theorem spike_eq (d : ℝ) (z : ℂ) : spike C j d z =
    ((d:ℂ) * (base C true)^2) * ((pole C j d-z)⁻¹*(pole C j (-d)-z)⁻¹) := by
  rw [← mul_inv,factor,mul_inv,spike,Spike.weight,div_eq_mul_inv]
  simp [mul_assoc,speed_ne C]

theorem approximation : ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ a : C(Edge s × I,ℂ),
    a ∈ Runge.algebra (trace C) s ∧ ∀ i, a i = spike C j d (trace C i) := by
  have ht : Tendsto (fun d : ℝ => -d) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (continuous_neg.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds,?_⟩
    exact eventually_mem_nhdsWithin.mono fun d hd => neg_ne_zero.mpr (ne_of_gt hd)
  filter_upwards [(near_pole C j).filter_mono (nhdsGT_le_nhdsNE _), ht.eventually (near_pole C j)] with d hd he
  obtain ⟨a,ha,ea⟩ := (Runge.good_iff _ _).mp hd
  obtain ⟨b,hb,eb⟩ := (Runge.good_iff _ _).mp he
  let B := Runge.algebra (trace C) s
  refine ⟨((d:ℂ)*base C true^2) • (a*b),B.smul_mem (B.mul_mem ha hb) _,fun i => ?_⟩
  rw [spike_eq,inv_eq_of_mul_eq_one_right (ea i),inv_eq_of_mul_eq_one_right (eb i)]
  rfl

end Ladder

end SharpPeriods.CurveComparison
