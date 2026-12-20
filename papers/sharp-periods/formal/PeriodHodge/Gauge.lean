module

public import PeriodHodge.Residue

@[expose] public section

/-!
# Changing a logarithmic frame

A single-valued gauge on the punctured disc transports a fundamental
solution without changing its right monodromy. The gauge may have a
pole at the origin.
-/

noncomputable section

open Matrix SharpPeriods.Exponential

namespace SharpPeriods.Disc.LogSolution

variable {r : ℕ} {A B : ℂ → Mat r} {c c' : ℝ}

def restrict (F : LogSolution A c) (h : c' ≤ c) : LogSolution A c' where
  Y := F.Y
  M := F.M
  unit w hw := F.unit w (hw.trans_le h)
  eqn w hw := F.eqn w (hw.trans_le h)
  deck w hw := F.deck w (hw.trans_le h)

theorem monodromy_unit (F : LogSolution A c) : IsUnit F.M := by
  let w : ℂ := ↑(c - 1)
  have hw : w.re < c := sub_one_lt _
  have hs : (w + turn).re < c := by simpa [turn, Complex.mul_re] using hw
  have h := F.unit _ hs
  rw [F.deck w hw] at h
  exact isUnit_of_mul_isUnit_right h

/-- The gauge equation is given for the logarithmic derivative. -/
def gauge (F : LogSolution A c) (T D : ℂ → Mat r)
    (hu : ∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.exp c → IsUnit (T z))
    (hd : ∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.exp c → ∀ i j,
      HasDerivAt (fun x => T x i j) (D z i j) z)
    (he : ∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.exp c → z • D z + T z * A z = B z * T z) :
    LogSolution B c where
  Y w := T (Complex.exp w) * F.Y w
  M := F.M
  unit w hw := (hu _ (Complex.exp_ne_zero _) (by rwa [Complex.norm_exp, Real.exp_lt_exp])).mul (F.unit w hw)
  eqn w hw i j := by
    let z := Complex.exp w
    have hz : z ≠ 0 := Complex.exp_ne_zero _
    have hl : ‖z‖ < Real.exp c := by rwa [Complex.norm_exp, Real.exp_lt_exp]
    change HasDerivAt _ ((B z * (T z * F.Y w)) i j) w
    rw [← mul_assoc, ← he _ hz hl, add_mul, mul_assoc, Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    change HasDerivAt (fun u => ∑ k, T (Complex.exp u) i k * F.Y u k j) _ w
    apply HasDerivAt.fun_sum
    intro k _
    have h := (hd z hz hl i k).comp w (Complex.hasDerivAt_exp w)
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm z]
    exact h.mul (F.eqn w hw k j)
  deck w hw := by
    have h : Complex.exp (w + turn) = Complex.exp w :=
      Complex.exp_eq_exp_iff_exists_int.mpr ⟨1, by simp [turn]⟩
    rw [h, F.deck w hw, mul_assoc]

end SharpPeriods.Disc.LogSolution
