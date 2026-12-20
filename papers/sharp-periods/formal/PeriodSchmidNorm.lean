module

public import PeriodSchmidNorm.Uniform

@[expose] public section

/-! # The one-variable Hodge norm estimate for a nilpotent chain. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

theorem bound (F : Grading upper r) (N : Mat r)
    (per : ∀z∈upper,F.H (z+1)=(NormedSpace.exp N)ᴴ * F.H z * NormedSpace.exp N)
    (k j : ℕ) (v : Fin r → ℂ) (hv : (N^(k+1)) *ᵥ v = 0) :
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → F.lengthSq ((N^j) *ᵥ v) (y * I) ≤ C * y ^ ((k:ℤ)-2*(j:ℤ)) := by
  obtain ⟨C,_,h⟩ := transported F N v k per hv j
  refine ⟨C,fun y hy => ?_⟩
  have b : y * I ∈ band := by simp [band,Complex.reProdIm,hy]
  simpa only [u,axis,one_mulVec,mul_im,ofReal_re,ofReal_im,I_im,I_re,mul_one,zero_mul,add_zero] using h _ b

structure Claims : Prop where
  vertical : ∀{r : ℕ} (F : Grading upper r) (N : Mat r),Periodic F N →
    ∀(k j : ℕ) (v : Vec r), (N^(k+1)) *ᵥ v = 0 →
    ∃ C : ℝ, ∀ y : ℝ, 1 ≤ y → F.lengthSq ((N^j) *ᵥ v) (y * I) ≤ C * y ^ ((k:ℤ)-2*(j:ℤ))
  strip : ∀{r : ℕ} (F : Grading upper r) (N : Mat r) (v : Vec r) (k : ℕ),
    Periodic F N → chain N v (k+1)=0 → ∀j,
    ∃C : ℝ,0≤C ∧ ∀z∈band,F.lengthSq (u N v j z) z ≤ C * z.im ^ ((k:ℤ)-2*(j:ℤ))
  subharmonic : ∀{r : ℕ} (F : Grading upper r) (N : Mat r) (v : Vec r) (k : ℕ),
    v≠0 → chain N v (k+1)=0 → ∀z∈upper,0≤lap (log (total F N v k)) z

theorem verified : Claims where
  vertical := bound
  strip := transported
  subharmonic F N v k e h _ hz := by
    rw [lap_log (jet F N hz v k).1 (total_pos F N hz v k e)]
    exact div_nonneg (sub_nonneg.mpr (inequality F N hz v k e h)) (sq_nonneg _)

end SharpPeriods.SchmidNorm
