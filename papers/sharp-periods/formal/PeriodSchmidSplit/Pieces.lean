module

public import PeriodSchmidSplit.Eigenvector

@[expose] public section

/-!
# Decomposition into Hodge components and the two grading operators
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}



structure Pieces (r n : ℕ) where
  E : Fin n → Mat r
  total : ∑ i,E i=1
  mul : ∀ i j,E i*E j=if i=j then E i else 0

variable {n : ℕ}
namespace Pieces
variable (P : Pieces r n)

theorem sum (v : Vec r) : ∑ i,P.E i *ᵥ v=v := by rw [← sum_mulVec,P.total,one_mulVec]

def diagonal (f : Fin n → ℝ) := ∑ i,f i • P.E i
abbrev G := P.diagonal (fun i => i.val)
abbrev J := P.diagonal (fun i => (-1)^i.val)

theorem left (f : Fin n → ℝ) (i : Fin n) : P.diagonal f*P.E i=f i • P.E i := by
  simp [diagonal,Finset.sum_mul,P.mul,smul_ite]

theorem right (f : Fin n → ℝ) (i : Fin n) : P.E i*P.diagonal f=f i • P.E i := by
  simp [diagonal,Finset.mul_sum,P.mul,smul_ite]

def block (A : Mat r) (i j : Fin n) := P.E i*A*P.E j

theorem row (A : Mat r) (i : Fin n) : ∑ j,P.block A i j=P.E i*A := by
  simp only [block,← Finset.mul_sum,P.total,mul_one]

theorem column (A : Mat r) (j : Fin n) : ∑ i,P.block A i j=A*P.E j := by
  simp only [block,← Finset.sum_mul,P.total,one_mul]

theorem ext {A B : Mat r} (e : ∀ i j,P.block A i j=P.block B i j) : A=B := by
  have t (i) : P.E i*A=P.E i*B := by rw [← P.row,← P.row];simp only [e]
  simpa only [← Finset.sum_mul,P.total,one_mul] using
    Finset.sum_congr rfl (fun i (_ : i∈Finset.univ) => t i)

theorem block_l (f : Fin n → ℝ) (A : Mat r) (i j : Fin n) :
    P.block (P.diagonal f*A) i j=f i • P.block A i j := by
  rw [block,← mul_assoc,P.right,smul_mul_assoc,smul_mul_assoc,block]

theorem block_r (f : Fin n → ℝ) (A : Mat r) (i j : Fin n) :
    P.block (A*P.diagonal f) i j=f j • P.block A i j := by
  rw [block,← mul_assoc (P.E i) A,mul_assoc,P.left,mul_smul_comm,block]

theorem block_sub (A B : Mat r) (i j : Fin n) : P.block (A-B) i j=P.block A i j-P.block B i j := by
  simp only [block,mul_sub,sub_mul]
theorem block_neg (A : Mat r) (i j : Fin n) : P.block (-A) i j= -P.block A i j := by simp [block]
theorem degree (A : Mat r) (i j : Fin n) :
    P.block (bracket P.G A) i j=((i.val:ℝ)-j.val) • P.block A i j := by
  rw [bracket,P.block_sub,P.block_l,P.block_r,sub_smul]
end Pieces


end SharpPeriods.SchmidSplit
