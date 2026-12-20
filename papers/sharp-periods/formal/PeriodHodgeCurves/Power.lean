module

public import PeriodHodgeCurves.Compact
public import PeriodAlteration.Blowup

@[expose] public section

/-!
# Descent of holomorphy and meromorphicity through a ramified power map
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

variable {f : ℂ → ℂ} {k : ℕ} (hk : 0 < k)
include hk

theorem analytic_power (h : AnalyticAt ℂ (fun z : ℂ => f (z^k)) 0) : AnalyticAt ℂ f 0 := by
  have hc := h.continuousAt.tendsto.comp (Alteration.root_zero_limit hk)
  simp only [comp_def,Alteration.root_pow,zero_pow hk.ne'] at hc
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
  filter_upwards [((Alteration.root_zero_limit hk).eventually h.eventually_analyticAt).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with z ha hz
  let a := Alteration.root hk z
  have he : a^k = z := Alteration.root_pow hk z
  have hn : a ≠ 0 := fun e => (show z ≠ 0 from hz) (by rw [← he,e,zero_pow hk.ne'])
  have hd : deriv (fun z : ℂ => z^k) a ≠ 0 := by
    rw [(hasDerivAt_pow k a).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (pow_ne_zero _ hn)
  rw [← he]
  exact ((analyticAt_comp_iff_of_deriv_ne_zero (analyticAt_id.pow k) hd).mp ha).differentiableAt

theorem power : MeromorphicAt (fun z : ℂ => f (z^k)) 0 ↔ MeromorphicAt f 0 := by
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,analytic_power hk ?_⟩
    have u := (analyticAt_id (𝕜:=ℂ) (z:=(0 : ℂ))).pow ((k-1)*m)
    have e (z : ℂ) : (z^k)^m = z^((k-1)*m) * z^m := by
      rw [← pow_mul,← pow_add,← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hk]
    simpa only [sub_zero,smul_eq_mul,e,mul_assoc,Pi.mul_def,Pi.pow_def,id_eq] using u.mul h
  intro h
  have u : MeromorphicAt f ((0 : ℂ)^k) := by rwa [zero_pow hk.ne']
  exact u.comp_analyticAt (g:=fun z : ℂ => z^k) (analyticAt_id.pow k)

end SharpPeriods.HodgeCurves
