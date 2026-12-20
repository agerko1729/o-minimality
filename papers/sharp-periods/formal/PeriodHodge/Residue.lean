module

public import PeriodHodge.Limits
public import PeriodGeometry.Quasi
import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-!
# The characteristic polynomial of local monodromy

In a logarithmic frame the transport around a circle tends to the
exponential of the residue as the radius tends to zero. All these
transports are conjugate to the deck matrix. This argument works for
resonant singularities and makes no diagonalizability assumption.
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology Matrix.Norms.Operator

namespace SharpPeriods.Disc

variable {r : ℕ}

/-- A fundamental matrix in the coordinate `z = exp w`. -/
structure LogSolution (A : ℂ → Mat r) (c : ℝ) where
  Y : ℂ → Mat r
  M : Mat r
  unit : ∀ w, w.re < c → IsUnit (Y w)
  eqn : ∀ w, w.re < c → ∀ i j,
    HasDerivAt (fun u => Y u i j) ((A (Complex.exp w) * Y w) i j) w
  deck : ∀ w, w.re < c → Y (w + turn) = Y w * M

private def loop (q : ℝ) (t : ℂ) := (q : ℂ) + turn * t

private theorem loop_re (q t : ℝ) : (loop q t).re = q := by
  simp [loop, turn, Complex.mul_re]

private theorem matrix_deriv {X : ℝ → Mat r} {D : Mat r} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => X s i j) (D i j) t) : HasDerivAt X D t := by
  have e (B : Mat r) : B = ∑ i, ∑ j, B i j • single i j (1 : ℂ) := by
    simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single B
  rw [show X = fun s => ∑ i, ∑ j, X s i j • single i j (1 : ℂ) from funext fun s => e (X s), e D]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (h i j).smul_const (single i j (1 : ℂ))

variable {A : ℂ → Mat r} {c : ℝ} (F : LogSolution A c)

private theorem loop_deriv {q : ℝ} (hq : q < c) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F.Y (loop q s))
      ((turn • A (Complex.exp (loop q t))) * F.Y (loop q t)) t := by
  apply matrix_deriv
  intro i j
  have h : HasDerivAt (loop q) turn (t : ℂ) := by
    unfold loop
    simpa only [mul_one] using ((hasDerivAt_id' (t : ℂ)).const_mul turn).const_add (q : ℂ)
  have d := ((F.eqn _ (by rwa [loop_re]) i j).comp (t : ℂ) h).comp_ofReal
  rw [smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, mul_comm]
  exact d

/-- The conjugating matrices themselves need not converge. -/
theorem LogSolution.transport (ha : ContinuousAt A 0) :
    Tendsto (fun q : ℝ => F.Y q * F.M * (F.Y q)⁻¹) atBot
      (𝓝 (NormedSpace.exp (turn • A 0))) := by
  let X := fun t : ℝ => NormedSpace.exp (t • (turn • A 0))
  let P := fun (q t : ℝ) => turn • A (Complex.exp (loop q t))
  let U := fun (q t : ℝ) => F.Y (loop q t) * (F.Y q)⁻¹
  have hY : ∀ᶠ q in atBot, U q 0 = X 0 ∧ ∀ t, HasDerivAt (U q) (P q t * U q t) t := by
    filter_upwards [eventually_lt_atBot c] with q hq
    constructor
    · simp only [U, X, loop, Complex.ofReal_zero, mul_zero, add_zero, zero_smul, NormedSpace.exp_zero]
      exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (F.unit q hq))
    · intro t
      dsimp only [P, U]
      rw [← mul_assoc]
      exact (loop_deriv F hq t).mul_const _
  have hP (ε : ℝ) (he : 0 < ε) : ∀ᶠ q in atBot, ∀ t, ‖P q t - turn • A 0‖ ≤ ε := by
    obtain ⟨δ, hd, hb⟩ := Metric.continuousAt_iff.mp (ha.const_smul turn) ε he
    filter_upwards [Real.tendsto_exp_atBot.eventually (eventually_lt_nhds hd)] with q hq t
    have hh : dist (Complex.exp (loop q t)) 0 < δ := by
      rwa [dist_zero_right, Complex.norm_exp, loop_re]
    exact le_of_lt (by simpa only [dist_eq_norm, Pi.smul_apply, P] using hb hh)
  have hh := transport_limit (hasDerivAt_exp_smul_const' (turn • A 0)) hY hP
  rw [one_smul] at hh
  apply hh.congr'
  filter_upwards [eventually_lt_atBot c] with q hq
  simp only [U, loop, Complex.ofReal_one, mul_one, F.deck q hq]

theorem LogSolution.charpoly (ha : ContinuousAt A 0) :
    F.M.charpoly = (NormedSpace.exp (turn • A 0)).charpoly := by
  apply Polynomial.funext
  intro b
  have hc : Continuous (fun X : Mat r => X.charpoly.eval b) := by
    simp only [Matrix.eval_charpoly]
    exact (continuous_const.sub continuous_id).matrix_det
  have h := hc.continuousAt.tendsto.comp (F.transport ha)
  apply tendsto_nhds_unique (show Tendsto (fun _ : ℝ => F.M.charpoly.eval b) atBot _ from tendsto_const_nhds)
  apply h.congr'
  filter_upwards [eventually_lt_atBot c] with q hq
  have hu := (isUnit_iff_isUnit_det _).mp (F.unit q hq)
  dsimp only [Function.comp_def]
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]

end SharpPeriods.Disc
