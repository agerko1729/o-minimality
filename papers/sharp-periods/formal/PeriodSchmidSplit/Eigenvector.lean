module

public import PeriodSchmidSplit.Degrees
public import PeriodHodgeSystem.Symmetry

@[expose] public section

/-!
# A normal operator agrees with its positive adjoint on real eigenspaces
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}



variable {H R T : Mat r} (h : H.PosDef) (b : Adjoint H T R) (c : bracket T R=0)
include h b c
theorem kernel {v : Vec r} (t : R *ᵥ v=0) : T *ᵥ v=0 := by
  by_contra n
  have u := h.dotProduct_mulVec_pos n
  change 0<Hodge.gram H (T *ᵥ v) (T *ᵥ v) at u
  rw [← Hodge.gram_conj,show Tᴴ*H=H*R from b,mul_assoc,← sub_eq_zero.mp c,
    Hodge.gram,← mulVec_mulVec,← mulVec_mulVec,t,mulVec_zero,mulVec_zero,dotProduct_zero] at u
  exact lt_irrefl _ u

theorem eigen {v : Vec r} (a : ℝ) (t : R *ᵥ v=a • v) : T *ᵥ v=a • v := by
  let J := a • (1:Mat r)
  have i : Adjoint H J J := (show Adjoint H 1 1 by simp [Adjoint]).smul a
  have m : bracket (T-J) (R-J)=0 := by
    simp only [bracket,sub_mul,mul_sub,J,smul_mul_assoc,mul_smul_comm,smul_sub,one_mul,mul_one]
    rw [sub_eq_zero.mp c]
    abel
  have k := kernel h (b.sub i) m (v:=v) (by simp [J,sub_mulVec,smul_mulVec,t])
  simpa only [sub_mulVec,J,smul_mulVec,one_mulVec,sub_eq_zero] using k


end SharpPeriods.SchmidSplit
