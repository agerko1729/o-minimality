module

public import PeriodSchmidNorm.Calculus
public import Mathlib.Analysis.Calculus.Deriv.ZPow

@[expose] public section

/-! # Positive weights for a nilpotent chain and their derivatives in the height variable. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

def degree (k i : ℕ) : ℤ := 2*(i:ℤ)-k
def rise (k i : ℕ) : ℝ := (i:ℝ)*((k:ℝ)+1-i)

def factor (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | i+1 => factor k i / rise k (i+1)

def w (k i : ℕ) (z : ℂ) := factor k i * z.im ^ degree k i
def a (k i : ℕ) (z : ℂ) := (degree k i : ℝ) / z.im
def b (k i : ℕ) (z : ℂ) := rise k i / z.im^2
variable (k i : ℕ) {z : ℂ} (hz : z∈upper)

theorem degree_real : (degree k i : ℝ) = 2*(i:ℝ)-k := by simp [degree]
theorem rise_pos (h : i < k) : 0 < rise k (i+1) := by
  have e : (i:ℝ)<k := Nat.cast_lt.mpr h
  unfold rise
  push_cast
  exact mul_pos (by positivity) (by linarith)

theorem factor_pos (h : i≤k) : 0 < factor k i := by
  induction i with
  | zero => exact zero_lt_one
  | succ i ih => exact div_pos (ih (by omega)) (rise_pos _ _ h)

theorem b_zero : b k 0 z = 0 := by simp [b,rise]
theorem b_last : b k (k+1) z = 0 := by simp [b,rise]

theorem balance : b k (i+1) z - b k i z = -(a k i z / z.im) := by
  simp only [a,b,rise,degree_real,Nat.cast_add,Nat.cast_one,div_div,pow_two]
  ring

include hz

theorem w_pos (hi : i≤k) : 0<w k i z := mul_pos (factor_pos _ _ hi) (zpow_pos hz _)

theorem shift (hi : i < k) : w k (i+1) z * b k (i+1) z = w k i z := by
  have hn := (rise_pos k i hi).ne'
  have hp : z.im ≠ 0 := ne_of_gt hz
  unfold w b
  rw [factor,show degree k (i+1) = degree k i + 2 by unfold degree;omega,
    zpow_add₀ hp]
  field_simp

theorem power_smooth (n : ℤ) : Smooth (fun z : ℂ => z.im^n) z := by
  have h : Smooth (fun z : ℂ => z.im) z := imCLM.contDiff.contDiffAt
  cases n with
  | ofNat n => exact h.pow n
  | negSucc n => exact (h.pow (n+1)).inv (pow_ne_zero _ (ne_of_gt hz))

theorem w_smooth : Smooth (w k i) z := contDiffAt_const.mul (power_smooth hz _)

theorem d_power (f : ℝ) (n : ℤ) (v : ℂ) :
    D v (fun t : ℂ => f * t.im^n) z = f * n * z.im^(n-1) * v.im := by
  have h := ((hasDerivAt_zpow n z.im (Or.inl (ne_of_gt hz))).const_mul f).comp_hasFDerivAt z imCLM.hasFDerivAt
  rw [mul_assoc f]
  exact congrArg (fun L : ℂ→L[ℝ]ℝ => L v) h.fderiv

theorem w_x : D 1 (w k i) z = 0 := by unfold w;rw [d_power hz,one_im,mul_zero]
theorem w_y : D I (w k i) z = w k i z * a k i z := by
  unfold w a
  rw [d_power hz,I_im,mul_one,zpow_sub₀ (ne_of_gt hz),_root_.zpow_one]
  ring

theorem w_lap : lap (w k i) z = w k i z * ((a k i z)^2 - a k i z / z.im) := by
  have x : D 1 (w k i) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [open_upper.mem_nhds hz] with t ht
    exact w_x k i ht
  have y : D I (w k i) =ᶠ[𝓝 z] fun t => (factor k i * degree k i) * t.im^(degree k i-1) := by
    filter_upwards [open_upper.mem_nhds hz] with t ht
    unfold w;rw [d_power ht,I_im,mul_one]
  rw [lap,d_congr 1 x,d_congr I y,d_const,d_power hz,I_im,mul_one,zero_add]
  unfold w a
  have hp : z.im≠0 := ne_of_gt hz
  simp only [zpow_sub₀ hp,_root_.zpow_one,Int.cast_sub,Int.cast_one]
  ring
end SharpPeriods.SchmidNorm
