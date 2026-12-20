module

public import PeriodSchmidNorm.Equation

@[expose] public section

/-! # Scalar lengths of the transported nilpotent chain. -/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology ContDiff
namespace SharpPeriods.SchmidNorm
open Hodge
variable {r : ℕ}

variable (F : Grading upper r) (N : Mat r) {z : ℂ} (hz : z∈upper)

variable (v : Vec r) (i : ℕ)
abbrev chain := (N^i) *ᵥ v
abbrev u (z : ℂ) := U N z *ᵥ chain N v i
def m (z : ℂ) := P (Metric F N z) (chain N v i) (chain N v i)

theorem succ : N *ᵥ chain N v i = chain N v (i+1) := by rw [chain,chain,pow_succ',mulVec_mulVec]
theorem killed {k : ℕ} (h : chain N v (k+1)=0) (hi : k < i) : chain N v i = 0 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ i by omega)
  rw [chain,add_comm (k+1),pow_add,←mulVec_mulVec,show (N^(k+1)) *ᵥ v = 0 from h,mulVec_zero]

theorem pair_at (j : ℕ) :
    P (Metric F N z) (chain N v i) (chain N v j) = P (F.H z) (u N v i z) (u N v j z) :=
  twist ..

theorem cov_at (M : Mat r) (j : ℕ) :
    P (cov F N z M) (chain N v i) (chain N v j) = P (F.H z) (u N v i z) (M *ᵥ u N v j z) := by
  rw [cov,V,twist,right]

include hz
theorem m_smooth : Smooth (m F N v i) z :=
  (read (chain N v i) (chain N v i)).contDiff.contDiffAt.comp z (smooth F N hz)

theorem m_d (b : ℂ) : D b (m F N v i) z = P (D b (Metric F N) z) (chain N v i) (chain N v i) :=
  d_map b (read _ _) (smooth F N hz).diff

theorem m_y : D I (m F N v i) z = P (F.H z) (u N v i z) (B F z *ᵥ u N v i z) := by
  rw [m_d F N hz,height F N hz,cov_at]

theorem m_x : D 1 (m F N v i) z =
    P (F.H z) (u N v i z) (A F z *ᵥ u N v i z) - 2 * P (F.H z) (u N v i z) (u N v (i+1) z) := by
  rw [m_d F N hz,horizontal F N hz,minus,minus,left,right,succ,pair_at,pair_at,cov_at,
    symmetric _ (u N v (i+1) z) _ (F.pos z hz).isHermitian]
  ring

theorem m_lap : lap (m F N v i) z =
    let x := u N v i z
    let y := u N v (i+1) z
    let w := u N v (i+2) z
    let p := P (F.H z)
    p (A F z *ᵥ x) (A F z *ᵥ x) + p (B F z *ᵥ x) (B F z *ᵥ x) +
      2*p x w + 2*p y y - 4*p (A F z *ᵥ x) y := by
  have e : lap (m F N v i) z = P (lap (Metric F N) z) (chain N v i) (chain N v i) :=
    lap_map (read _ _) (smooth F N hz)
  dsimp only
  rw [e,lap_metric F N hz]
  simp only [plus,minus,right N,left N,succ,pair_at,cov_at,add_mulVec,add₂,←mulVec_mulVec]
  rw [slide (adjA F hz),slide (adjB F hz),slide (adjA F hz) (u N v i z) (u N v (i+1) z),
    symmetric _ (u N v (i+1) z) (A F z *ᵥ u N v i z) (F.pos z hz).isHermitian,
    symmetric _ (u N v (i+1+1) z) _ (F.pos z hz).isHermitian]
  ring
end SharpPeriods.SchmidNorm
