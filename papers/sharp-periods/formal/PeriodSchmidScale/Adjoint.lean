module

public import PeriodSchmidScale.Generator

@[expose] public section

/-!
# The initial endomorphism is nilpotent and self-adjoint for the graded form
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


theorem conjugates (h : t≠0) : SemiconjBy (dilation d t) ((t:ℂ)^2 • N) (speed d t N) := by
  unfold SemiconjBy speed zoom
  rw [mul_smul_comm,smul_mul_assoc,mul_assoc,inv_dilation _ _ h,mul_one]

theorem nilpotent (h : drops d N) (p : IsNilpotent N) : IsNilpotent (initial d N) := by
  obtain ⟨k,w⟩ := p
  refine ⟨k,tendsto_nhds_unique_of_eventuallyEq ((converges d N h).pow k) tendsto_const_nhds ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have a := ((conjugates d x N hx.ne').pow_right k).eq
  rw [smul_pow,w,smul_zero,mul_zero] at a
  rw [← mul_one (speed d x N ^ k),← dilation_inv d x hx.ne',← mul_assoc,← a,zero_mul]

abbrev form := dilation d t⁻¹*Q*dilation d t⁻¹

theorem adjoint_speed (h : t≠0) (a : Adjoint Q N N) :
    Adjoint (form d t Q) (speed d t N) (speed d t N) := by
  have k (V : Mat r) : dilation d t*(dilation d t⁻¹*V)=V := by
    rw [← mul_assoc,dilation_inv _ _ h,one_mul]
  have j (V : Mat r) : dilation d t⁻¹*(dilation d t*V)=V := by
    rw [← mul_assoc,inv_dilation _ _ h,one_mul]
  have u : Nᴴ*(Q*dilation d t⁻¹)=Q*(N*dilation d t⁻¹) := by rw [← mul_assoc,show Nᴴ*Q=_ from a,mul_assoc]
  unfold Adjoint speed zoom form
  simp only [conjTranspose_smul,conjTranspose_mul,dilation_star,smul_mul_assoc,mul_smul_comm,
    star_pow,Complex.star_def,Complex.conj_ofReal,mul_assoc,k,j,u]

theorem adjoint_initial {l : Filter ℝ} [l.NeBot] (e : l ≤ atTop) (h : drops d N) (a : Adjoint Q N N)
    (u : Tendsto (fun t => form d t Q) l (𝓝 (dualForm d Q))) :
    Adjoint (dualForm d Q) (initial d N) (initial d N) := by
  have v := (converges d N h).mono_left e
  have j := (continuous_id.matrix_conjTranspose.tendsto (initial d N)).comp v
  refine tendsto_nhds_unique_of_eventuallyEq (j.mul u) (u.mul v) ?_
  filter_upwards [e (eventually_gt_atTop (0:ℝ))] with x hx
  exact adjoint_speed d x N Q hx.ne' a


end SharpPeriods.SchmidScale
