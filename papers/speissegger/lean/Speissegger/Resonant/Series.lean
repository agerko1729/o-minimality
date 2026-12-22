module

public import Speissegger.Resonant.Domain

/-! # Exact geometric sums and their coefficient polynomials -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Resonant
open Question
set_option autoImplicit false


def series : DulacSeries where
  exponent j := (j:ℝ)+1
  positive := by norm_num
  increasing := by intro i j h; exact add_lt_add_left (Nat.cast_lt.mpr h) 1
  divergent := by
    refine tendsto_atTop_mono (fun j : ℕ => le_add_of_nonneg_right zero_le_one) ?_
    exact tendsto_natCast_atTop_atTop
  polynomial j := (-Polynomial.X)^j
  leading := ⟨1,zero_lt_one,by simp⟩

theorem degrees (j : ℕ) : (series.polynomial j).natDegree = j := by
  simp [series,Polynomial.natDegree_pow]

def ratio (z : ℂ) := -z*Complex.exp (-z)

lemma term (j : ℕ) (z : ℂ) :
    (series.polynomial j).eval₂ (algebraMap ℝ ℂ) z * Complex.exp ((-series.exponent j : ℝ)*z) =
      Complex.exp (-z) * (ratio z)^j := by
  have he : ((-series.exponent j : ℝ) : ℂ)*z = (j:ℂ)*(-z)+(-z) := by
    unfold series
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_nat_mul]
  change ((-Polynomial.X : Polynomial ℝ)^j).eval₂ _ _ * _ = _
  rw [Polynomial.eval₂_pow,Polynomial.eval₂_neg,Polynomial.eval₂_X,ratio,mul_pow]
  ring

lemma zeroth (z : ℂ) : series.partialSum 0 z = Complex.exp (-z) := by
  simp only [DulacSeries.partialSum,term,zero_add,Finset.sum_range_one,pow_zero,mul_one]

lemma successive (j : ℕ) (z : ℂ) :
    series.partialSum (j+1) z = series.partialSum j z + Complex.exp (-z)*(ratio z)^(j+1) := by
  rw [DulacSeries.partialSum,Finset.sum_range_succ,term]
  rfl

lemma first_step {z : ℂ} (hn : divisor z ≠ 0) :
    continuation z - Complex.exp (-z) = continuation z * ratio z := by
  have he : continuation z * divisor z = Complex.exp (-z) := div_mul_cancel₀ _ hn
  unfold divisor at he
  unfold ratio
  linear_combination he

theorem remainder {z : ℂ} (hn : divisor z ≠ 0) (j : ℕ) :
    continuation z - series.partialSum j z = continuation z * (ratio z)^(j+1) := by
  induction j with
  | zero => simpa only [zeroth,zero_add,pow_one] using first_step hn
  | succ j ih =>
    rw [successive,sub_add_eq_sub_sub,ih,← sub_mul,first_step hn,pow_succ (ratio z) (j+1)]
    ring

theorem norm_remainder {z : ℂ} (hn : divisor z ≠ 0) (j : ℕ) :
    ‖continuation z - series.partialSum j z‖ =
      (‖z‖^(j+1) * Real.exp (-z.re) / ‖divisor z‖) * Real.exp (-series.exponent j*z.re) := by
  have he : -series.exponent j*z.re = ((j+1 : ℕ):ℝ)*(-z.re) := by
    change -((j:ℝ)+1)*z.re = _
    push_cast
    ring
  rw [he,Real.exp_nat_mul,remainder hn,norm_mul,norm_pow]
  change ‖Complex.exp (-z) / divisor z‖ * ‖-z*Complex.exp (-z)‖^(j+1) = _
  rw [norm_div,norm_mul,norm_neg,Complex.norm_exp,Complex.neg_re,mul_pow]
  ring

end Speissegger.Resonant
