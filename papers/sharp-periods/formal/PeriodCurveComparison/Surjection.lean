module

public import PeriodCurveComparison.Separated
public import PeriodCurveComparison.Integrals

@[expose] public section

/-!
# Surjectivity onto all Čech data on the punctured line
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

namespace Ladder
open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s)
open Matrix MeasureTheory intervalIntegral
variable {r : ℕ} {A : ℂ → Mat r} (h : Hol A (line s))

def atom (j : Index s) (w : Vector r) (e : Edge s) (k : Fin r) :=
  if e = chosen j then (Real.pi:ℂ)*coeff C h w e k (1/2) else 0

theorem atom_mem (j : Index s) (w : Vector r) :
    delta (atom C h j w) ∈ differences C A := by
  have he : Tendsto (fun d => integrals C h w (spike C j d)) (𝓝[>] 0) (𝓝 (atom C h j w)) :=
    tendsto_pi_nhds.mpr fun e => tendsto_pi_nhds.mpr fun k => limit C j e (coeff_diff C h w e k)
  apply (differences C A).closed_of_finiteDimensional.mem_of_tendsto
    ((delta_cont.tendsto _).comp he)
  filter_upwards [approximation C j] with d hd
  obtain ⟨a,ha,ea⟩ := hd
  change delta (integrals C h w (spike C j d)) ∈ differences C A
  rw [← effect_eq C h w ea]
  exact attained C h w ha

theorem dual_value (j : Index s) (v : Vector r) :
    ∃ w : Vector r, ∀ k, w ⬝ᵥ test C h true j k (center C j) = v k := by
  obtain ⟨y,hy,he⟩ := primitives C h Rational.zero true _ (at_side C true j) v
  refine ⟨y (center C j),fun k => ?_⟩
  let f := fun z => y z ⬝ᵥ test C h true j k z
  have hd (z) (hz : z ∈ C.U true) : HasDerivAt f 0 z := by
    simpa only [Pi.zero_apply,zero_dotProduct] using hy.pair (test_column C h true j k) hz
  have hc : IsPreconnected (C.U true) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  have eq : f (center C j) = f (C.sample j) :=
    (C.openU true).is_const_of_deriv_eq_zero hc (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hd z hz).deriv) (stays C (chosen j) (1/2)) (at_side C true j)
  simpa only [f,he,test_sample,dotProduct_single,mul_one] using eq

include h in
theorem single_mem (j : Index s) (v : Vector r) : Pi.single j v ∈ differences C A := by
  obtain ⟨w,hw⟩ := dual_value C h j v
  let c := -((Real.pi:ℂ)*base C true)
  have hn : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (speed_ne C))
  apply ((differences C A).smul_mem_iff hn).mp
  have eq : c • (Pi.single j v : Data s r) = delta (atom C h j w) := by
    ext i k
    by_cases e : i = j
    · subst i
      simp [delta,atom,chosen,-one_div]
      change c * v k = -((Real.pi:ℂ)*((w ⬝ᵥ test C h true j k (center C j)) * base C true))
      rw [hw]
      unfold c
      ring
    · simp [delta,atom,chosen,e]
  rw [eq]
  exact atom_mem C h j w

end Ladder

open AlgebraicBundleLine (Cut)
variable {s : Finset ℂ} (C : Cut s) {r : ℕ}
variable {A : ℂ → Mat r} {b : ℂ → Vector r}

/-- Every Čech cocycle, specified by its values in the components of the
overlap, comes from a regular algebraic one-form. -/
theorem periods (h : Hol A (line s)) (v : Data s r) :
    ∃ b x y, Rational s b ∧ Solves A (C.U true) b x ∧ Solves A (C.U false) b y ∧
      ∀ i, x (C.sample i) - y (C.sample i) = v i := by
  change v ∈ differences C A
  rw [← Finset.univ_sum_single v]
  exact (differences C A).sum_mem fun j _ => Ladder.single_mem C h j _

end SharpPeriods.CurveComparison
