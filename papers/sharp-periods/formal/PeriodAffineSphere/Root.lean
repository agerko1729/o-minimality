module

public import PeriodAffineSphere.Slot
public import PeriodSphere.Parameters

@[expose] public section

/-!
# Algebraic constants through inverse square roots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

variable (K : Type) [CommRing K] {R : Type} [CommRing R] [Algebra K R] {m : ℕ}
  (v : Word R m) (j : Fin m)

theorem root (b z : R) (hb : b ∈ constant K v j) (hz : z^2*b = 1)
    (c : R) (hc : 2*c = 1) : z ∈ constant K v j := by
  have he := congrArg (slot K v j) hz
  change slot K v j b = 0 at hb
  rw [slot_mul,hb,smul_zero,zero_add,slot_one,pow_two,slot_mul,← add_smul,← mul_smul] at he
  have hu : (c*z)*(b*(z+z)) = 1 := by
    calc
      _ = (2*c)*(z^2*b) := by ring
      _ = 1 := by rw [hc,hz,one_mul]
  change slot K v j z = 0
  calc
    _ = (c*z) • ((b*(z+z)) • slot K v j z) := by rw [← mul_smul,hu,one_smul]
    _ = 0 := by rw [he,smul_zero]

theorem polynomial {ι S : Type} [CommRing S] [Algebra S K] [Algebra S R] [IsScalarTower S K R]
    (A : Subalgebra K R) (y : ι → R) (hy : ∀ i, y i ∈ A) (p : MvPolynomial ι S) :
    MvPolynomial.aeval y p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [MvPolynomial.aeval_C,IsScalarTower.algebraMap_apply S K R]; exact A.algebraMap_mem _
  | add _ _ h g => rw [map_add]; exact A.add_mem h g
  | mul_X _ i h => rw [map_mul,MvPolynomial.aeval_X]; exact A.mul_mem h (hy i)
end SharpPeriods.AlgSphere
