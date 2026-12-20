module

public import PeriodSchmidScale.Basic

@[expose] public section

/-!
# The degree minus two part is the limit of the rescaled residue
-/

noncomputable section

namespace SharpPeriods.SchmidScale

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open Filter
open scoped Topology
variable (d : Fin r → ℤ) (t : ℝ) (N Q : Mat r)


def drops := ∀ i j,d j<d i+2 → N i j=0
def zoom := dilation d t*N*dilation d t⁻¹
def speed := (t:ℂ)^2 • zoom d t N

theorem power_limit {k : ℤ} (h : k≤0) :
    Tendsto (fun x : ℝ => ((x^k:ℝ):ℂ)) atTop (𝓝 (if k=0 then 1 else 0)) := by
  rcases h.eq_or_lt with rfl|h
  · simp
  simp only [ite_eq_right (ne_of_lt h)]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_zpow_atTop_zero h)

theorem speed_apply (i j : Fin r) (h : t≠0) :
    speed d t N i j=((t^(d i+2-d j):ℝ):ℂ)*N i j := by
  simp only [speed,zoom,dilation,Matrix.smul_apply,mul_diagonal,diagonal_mul,smul_eq_mul]
  rw [zpow_sub₀ h,zpow_add₀ h,_root_.inv_zpow,div_eq_mul_inv]
  push_cast
  rw [zpow_two]
  ring

theorem converges (h : drops d N) :
    Tendsto (fun t => speed d t N) atTop (𝓝 (initial d N)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases p : d j<d i+2
  · simp [speed,zoom,dilation,initial,h i j p]
  have a := (power_limit (k := d i+2-d j) (by omega)).mul_const (N i j)
  simp only [sub_eq_zero,ite_mul,one_mul,zero_mul] at a
  refine a.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (speed_apply d x N i j hx.ne').symm

theorem bracket_initial : SchmidOrbit.Lowers (degree d) (initial d N) := by
  unfold SchmidOrbit.Lowers bracket degree
  ext i j
  simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.add_apply,diagonal_mul,mul_diagonal]
  by_cases h : d i+2=d j
  · rw [← h,Int.cast_add,Int.cast_two]
    ring
  simp [initial,h]

theorem skew_degree : Adjoint (dualForm d Q) (degree d) (-(degree d)) := by
  unfold Adjoint degree
  rw [diagonal_conjTranspose,mul_neg]
  ext i j
  simp only [Matrix.neg_apply,diagonal_mul,mul_diagonal,Pi.star_apply,star_intCast]
  by_cases h : d i+d j=0
  · rw [show d j= - d i by omega,Int.cast_neg]
    ring
  simp [dualForm,h]


end SharpPeriods.SchmidScale
