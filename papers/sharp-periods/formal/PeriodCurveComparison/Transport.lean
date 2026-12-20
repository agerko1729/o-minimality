module

public import PeriodCurveComparison.Ladder
public import PeriodCurveComparison.Differences

@[expose] public section

/-!
# Path integration in the horizontal dual frame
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

def test (u : Bool) (i : Index s) (k : Fin r) : ℂ → Vector r :=
  (column (C.openU u) (h.mono (side C u)) (at_side C u i) (Pi.single k 1)).choose

theorem test_column (u i k) : Column A (C.U u) (test C h u i k) :=
  (column (C.openU u) (h.mono (side C u)) (at_side C u i) (Pi.single k 1)).choose_spec.1

theorem test_sample (u i k) : test C h u i k (C.sample i) = Pi.single k 1 :=
  (column (C.openU u) (h.mono (side C u)) (at_side C u i) (Pi.single k 1)).choose_spec.2

theorem along (e : Edge s) (t : ℝ) {f : ℂ → ℂ} {v : ℂ} (hf : HasDerivAt f v (path C e t)) :
    HasDerivAt (fun t => f (path C e t)) (v * speed C e) t := by
  have hg : HasDerivAt (fun z : ℂ => origin C e + z * speed C e) (speed C e) (t:ℂ) := by
    simpa using ((hasDerivAt_id' (t:ℂ)).mul_const (speed C e)).const_add (origin C e)
  exact (hf.comp (t:ℂ) hg).comp_ofReal

def coeff (w : Vector r) (e : Edge s) (k : Fin r) (t : ℝ) :=
  (w ⬝ᵥ test C h e.1 e.2.1 k (path C e t)) * speed C e

theorem coeff_diff (w : Vector r) (e k) : Differentiable ℝ (coeff C h w e k) := by
  intro t
  apply DifferentiableAt.mul_const
  apply DifferentiableAt.fun_sum
  intro j _
  exact (along C e t (hasDerivAt_pi.mp (test_column C h _ _ _ _ (stays C e t)) j)).differentiableAt.const_mul _

theorem integrate {a : ℂ → ℂ} (ha : Regular s a) (w : Vector r) (e : Edge s) (k : Fin r)
    {y : ℂ → Vector r} (hy : Solves A (C.U e.1) (fun z => a z • w) y) :
    (∫ t in (0:ℝ)..1, a (path C e t)*coeff C h w e k t) =
      y (path C e 1) ⬝ᵥ test C h e.1 e.2.1 k (path C e 1) -
      y (path C e 0) ⬝ᵥ test C h e.1 e.2.1 k (path C e 0) := by
  apply integral_eq_sub_of_hasDerivAt (f := fun t => y (path C e t) ⬝ᵥ test C h e.1 e.2.1 k (path C e t))
  · intro t _
    have ht := along C e t (hy.pair (test_column C h e.1 e.2.1 k) (stays C e t))
    simpa only [smul_dotProduct,smul_eq_mul,mul_assoc,coeff] using ht
  · have hd : Differentiable ℝ (fun t => a (path C e t)) := fun t =>
      (along C e t (ha.diff (side C _ (stays C e t))).hasDerivAt).differentiableAt
    exact (hd.continuous.mul (coeff_diff C h w e k).continuous).intervalIntegrable _ _

end Ladder

end SharpPeriods.CurveComparison
