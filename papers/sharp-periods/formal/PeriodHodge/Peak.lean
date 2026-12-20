module

public import PeriodHodge.Plane
import Mathlib.Analysis.Calculus.DerivativeTest

@[expose] public section

/-!
# Second derivatives at an interior maximum
-/

open Filter Complex
open scoped Topology

namespace SharpPeriods.Hodge

private theorem line_max {g : ℝ → ℝ} {x : ℝ} (h : IsLocalMax g x) (hc : ContinuousAt g x) :
    deriv (deriv g) x ≤ 0 := by
  by_contra! hp
  have h' := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hc
  have he : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [h, h'] with y hy hy' using le_antisymm hy hy'
  have hh : deriv g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    exact (show g =ᶠ[𝓝 y] fun _ => g x from hy).deriv_eq.trans (deriv_const _ _)
  rw [hh.deriv_eq, deriv_const] at hp
  exact lt_irrefl _ hp

theorem dd_max {f : ℂ → ℝ} {z : ℂ} (hf : Smooth f z) (hm : IsLocalMax f z) (v : ℂ) :
    D v (D v f) z ≤ 0 := by
  let L := fun t : ℝ => z + t • v
  have e : L 0 = z := by simp [L]
  have hc : ContinuousAt L 0 := continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have ht : Tendsto L (𝓝 0) (𝓝 z) := by rw [← e]; exact hc
  have hd : ∀ᶠ x in 𝓝 z, DifferentiableAt ℝ f x :=
    ((hf.of_le (m := 1) (by simp)).eventually (by simp)).mono (fun _ h => h.differentiableAt one_ne_zero)
  have h1 : deriv (f ∘ L) =ᶠ[𝓝 0] D v f ∘ L := by
    filter_upwards [ht.eventually hd] with t hh
    exact (line_deriv z v hh).deriv
  have h2 : deriv (D v f ∘ L) 0 = D v (D v f) z := by
    have h := line_deriv z v (t := 0) (e.symm ▸ (hf.d v).diff)
    simpa only [Function.comp_def, L, zero_smul, add_zero] using h.deriv
  rw [← h2, ← h1.deriv_eq]
  exact line_max ((e.symm ▸ hm).comp_continuous hc) ((e.symm ▸ hf.continuousAt).comp hc)

theorem lap_max {f : ℂ → ℝ} {z : ℂ} (hf : Smooth f z) (hm : IsLocalMax f z) : lap f z ≤ 0 :=
  add_nonpos (dd_max hf hm 1) (dd_max hf hm I)

end SharpPeriods.Hodge
