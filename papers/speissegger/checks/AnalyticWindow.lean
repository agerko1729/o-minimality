import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Analytic endpoint equations on a smaller phase region

Fixing the initial point at (-1, 0) leaves a graph which cannot be the
zero set of even a singular analytic equation near (0, 0). All inputs
are piecewise polynomial. The argument only uses the slice y = 0.
-/

set_option autoImplicit false
open Filter Set Topology
noncomputable section
namespace Speissegger.WindowExample

def slope (x : ℝ) : ℝ := max x 0 ^ 2

def solution (x : ℝ) : ℝ := max x 0 ^ 3 / 3

private theorem power_deriv {n : ℕ} (hn : 1 < n) (x : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ n) (n * max x 0 ^ (n-1)) x := by
  have left (h : x ≤ 0) : HasDerivWithinAt (fun t : ℝ => max t 0 ^ n)
      (n * max x 0 ^ (n-1)) (Iic 0) x := by
    rw [max_eq_right h, zero_pow (by omega), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr_of_mem ?_ h
    intro t ht
    simp only [max_eq_right (show t ≤ 0 from ht), zero_pow (by omega : n ≠ 0)]
  have right (h : 0 ≤ x) : HasDerivWithinAt (fun t : ℝ => max t 0 ^ n)
      (n * max x 0 ^ (n-1)) (Ici 0) x := by
    rw [max_eq_left h]
    refine (hasDerivAt_pow n x).hasDerivWithinAt.congr_of_mem ?_ h
    intro t ht
    rw [max_eq_left (show 0 ≤ t from ht)]
  rcases lt_trichotomy x 0 with h | h | h
  · exact (left h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((left h.le).union (right h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (right h.le).hasDerivAt (Ici_mem_nhds h)

theorem slope_C1 : ContDiff ℝ 1 (fun z : ℝ × ℝ => slope z.1) := by
  have h (x : ℝ) : HasDerivAt slope (2 * max x 0) x := by
    unfold slope
    simpa using power_deriv (n := 2) (by decide) x
  have hh : ContDiff ℝ 1 slope := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (h x).differentiableAt, ?_⟩
    rw [show deriv slope = fun x => 2 * max x 0 from funext fun x => (h x).deriv]
    fun_prop
  exact hh.comp contDiff_fst

theorem solves : solution (-1) = 0 ∧ ∀ x : ℝ, HasDerivAt solution (slope x) x := by
  refine ⟨by norm_num [solution], fun x => ?_⟩
  unfold solution slope
  simpa using (power_deriv (n := 3) (by decide) x).div_const 3

/-- An analytic zero set on a neighbourhood of the endpoint cannot agree
there with this solution graph. No derivative condition is imposed. -/
theorem no_analytic_equation (g : ℝ × ℝ → ℝ) (hg : AnalyticAt ℝ g (0,0)) :
    ¬ (∀ᶠ z in 𝓝 ((0,0) : ℝ × ℝ), g z = 0 ↔ solution z.1 = z.2) := by
  intro he
  let k := fun x : ℝ => (x, (0 : ℝ))
  have ha : AnalyticAt ℝ k 0 := analyticAt_id.prod analyticAt_const
  have hd : ∀ᶠ x in 𝓝 (0 : ℝ), g (k x) = 0 ↔ solution x = 0 :=
    ha.continuousAt.eventually he
  rcases (hg.comp_of_eq ha rfl).eventually_eq_zero_or_eventually_ne_zero with hz | hn
  · have hp := (hd.and hz).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨x, ⟨heq, hx⟩, hpos⟩ := (hp.and self_mem_nhdsWithin).exists
    have hpos' : 0 < x := hpos
    have hh : 0 < solution x := by unfold solution; rw [max_eq_left hpos'.le]; positivity
    exact hh.ne' (heq.mp hx)
  have hne : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_lt hx
  have hp := (hd.filter_mono nhdsWithin_le_nhds).and (hn.filter_mono hne)
  obtain ⟨x, ⟨heq, hx⟩, hneg⟩ := (hp.and self_mem_nhdsWithin).exists
  have hneg' : x < 0 := hneg
  exact hx (heq.mpr (by simp [solution, max_eq_right hneg'.le]))

end Speissegger.WindowExample

#print axioms Speissegger.WindowExample.slope_C1
#print axioms Speissegger.WindowExample.solves
#print axioms Speissegger.WindowExample.no_analytic_equation
