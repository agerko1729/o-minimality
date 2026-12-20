module

public import PeriodSchmidNorm
public import PeriodSchmidScale.Basic
public import PeriodRelativeMonodromy.Centered

@[expose] public section

/-! # Hodge norm growth on the monodromy weight filtration. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidMatrix
open Hodge SchmidScale SchmidSplit
variable {r n : ℕ}

open SchmidNorm (P length)
open RelativeMonodromy (string centered)

theorem power_apply (N : Mat r) (v : Vec r) (j : ℕ) :
    (N.mulVecLin^j) v = (N^j) *ᵥ v := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',Module.End.mul_apply,ih,mulVecLin_apply,mulVec_mulVec,pow_succ']

theorem growth (F : Grading upper r) (N : Mat r) (per : SchmidNorm.Periodic F N)
    (d : ℤ) (v : Vec r) (h : v ∈ centered N.mulVecLin d) :
    ∃C : ℝ, ∀y : ℝ, 1 ≤ y → F.lengthSq v (y * I) ≤ C * y^d := by
  let M := fun v : Vec r => ∃C : ℝ, ∀y : ℝ, 1 ≤ y → F.lengthSq v (y * I) ≤ C * y^d
  have o : M 0 := ⟨0,fun y _ => by simp only [length,SchmidNorm.zero₁,zero_mul,le_refl]⟩
  refine Submodule.iSup_induction (string N.mulVecLin d) (motive := M) h ?_ o ?_
  · rintro j _ ⟨w,hw,rfl⟩
    change (N.mulVecLin^(d+2*j+1).toNat) w = 0 at hw
    by_cases e : 0 ≤ d+2*j
    · let k := (d+2*j).toNat
      have a : (d+2*j+1).toNat = k+1 := by dsimp [k]; omega
      have b : (k:ℤ)-2*j = d := by dsimp [k]; omega
      rw [power_apply,a] at hw
      rw [power_apply]
      simpa only [M,b] using SchmidNorm.bound F N per k j w hw
    · have a : (d+2*j+1).toNat = 0 := by omega
      rw [a,pow_zero,Module.End.one_apply] at hw
      rw [hw,map_zero]
      exact o
  · rintro x z ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨2*(C+D),fun y hy => ?_⟩
    have hu : (y:ℂ)*I ∈ upper := by simpa [upper] using lt_of_lt_of_le zero_lt_one hy
    have hp := SchmidNorm.nonneg _ (x-z) (F.pos _ hu)
    have hx := hC y hy
    have hz := hD y hy
    simp only [length,SchmidNorm.add₁,SchmidNorm.add₂,SchmidNorm.sub₁,SchmidNorm.sub₂] at *
    linarith

end SharpPeriods.SchmidMatrix
