module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

/-!
# Inverting the Euler operator on analytic germs
-/

noncomputable section

open Set Filter Metric
open scoped Classical Topology BigOperators

namespace SharpPeriods.Poincare

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

open FormalMultilinearSeries
variable {x : E} {p : FormalMultilinearSeries ℂ E H} {r : ENNReal} {f : E → H}

/-- Radial differentiation about `x`, plus the weight of a form. -/
def euler (x : E) (k : ℕ) (f : E → H) (z : E) : H :=
  fderiv ℂ f z (z - x) + k • f z

def divide (k : ℕ) (p : FormalMultilinearSeries ℂ E H) : FormalMultilinearSeries ℂ E H :=
  fun n => ((n+k : ℕ) : ℂ)⁻¹ • p n

theorem radius {k : ℕ} (hk : 0 < k) : p.radius ≤ (divide k p).radius := by
  apply radius_le_of_le
  intro n
  rw [divide, norm_smul, norm_inv, norm_natCast]
  apply mul_le_of_le_one_left (norm_nonneg _)
  apply inv_le_one_of_one_le₀
  exact_mod_cast (show 1 ≤ n+k by omega)

variable [CompleteSpace H]

theorem euler_sum (k : ℕ) (h : HasFPowerSeriesOnBall f p x r) {y : E} (hy : y ∈ eball 0 r) :
    HasSum (fun n : ℕ => (n+k) • p n (fun _ => y)) (euler x k f (x+y)) := by
  have d : HasSum (fun n : ℕ => n • p n (fun _ => y)) (fderiv ℂ f (x+y) y) := by
    apply (hasSum_nat_add_iff' 1).1
    have t := (h.fderiv.hasSum hy).mapL (ContinuousLinearMap.apply ℂ H y)
    simpa only [Finset.sum_range_one, zero_smul, sub_zero, ContinuousLinearMap.apply_apply,
      derivSeries_apply_diag] using t
  simpa only [euler, add_sub_cancel_left, add_nsmul] using d.add ((h.hasSum hy).const_smul k)

/-- Dividing each homogeneous component by its strictly positive
total weight preserves the radius of convergence. -/
theorem exists_euler (k : ℕ) (hk : 0 < k) (hf : AnalyticAt ℂ f x) :
    ∃ g : E → H, AnalyticAt ℂ g x ∧ euler x k g =ᶠ[𝓝 x] f := by
  obtain ⟨p, r, hp⟩ := hf
  let q := divide k p
  let g := fun z => q.sum (z-x)
  have hr : r ≤ q.radius := hp.r_le.trans (radius hk)
  have hg : HasFPowerSeriesOnBall g q x r := by
    refine ⟨hr, hp.r_pos, fun {y} hy => ?_⟩
    have h := (q.hasFPowerSeriesOnBall (hp.r_pos.trans_le hr)).hasSum (eball_subset_eball hr hy)
    simpa only [g, add_sub_cancel_left, zero_add] using h
  refine ⟨g, hg.analyticAt, ?_⟩
  filter_upwards [eball_mem_nhds x hp.r_pos] with z hz
  have hy : z-x ∈ eball 0 r := by simpa only [mem_eball, edist_eq_enorm_sub, sub_zero] using hz
  have he : ∀ n, (n+k) • q n (fun _ => z-x) = p n (fun _ => z-x) := by
    intro n
    have hn : ((n+k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (n+k) • (((n+k : ℕ) : ℂ)⁻¹ • p n (fun _ => z-x)) = _
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have a := euler_sum k hg hy
  simp_rw [he] at a
  simpa only [add_sub_cancel] using a.unique (hp.hasSum hy)

end SharpPeriods.Poincare
