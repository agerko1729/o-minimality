module

public import PeriodSchmidSplit.Pieces

@[expose] public section

/-!
# Separating the diagonal and horizontal parts of an operator
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}


variable {n : ℕ}
namespace Pieces
variable (P : Pieces r n)

def shift (A : Mat r) (d : ℤ) := ∀ i j,(i.val:ℤ)-j.val≠d → P.block A i j=0

def horizontal (A : Mat r) (d : ℤ) := ∀ i j,i≠j → (i.val:ℤ)-j.val≠d → P.block A i j=0

def off (A : Mat r) (d : ℤ) := (d:ℝ) • bracket P.G A

theorem block_scale (x : ℝ) (A : Mat r) (i j : Fin n) :
    P.block (x • A) i j=x • P.block A i j := by rw [block,mul_smul_comm,smul_mul_assoc,block]

theorem off_block {A : Mat r} {d : ℤ} (h : P.horizontal A d) (k : d=1 ∨ d= -1) (i j : Fin n) :
    P.block (P.off A d) i j=if i=j then 0 else P.block A i j := by
  rw [off,P.block_scale,P.degree,smul_smul]
  split_ifs with a
  · rw [a,sub_self,mul_zero,zero_smul]
  by_cases e : (i.val:ℤ)-j.val=d
  · have u : (i.val:ℝ)-j.val=d := by exact_mod_cast e
    rw [u];rcases k with rfl|rfl <;> simp
  rw [h i j a e,smul_zero]

theorem split {A : Mat r} {d : ℤ} (h : P.horizontal A d) (k : d=1 ∨ d= -1) :
    P.shift (A-P.off A d) 0 ∧ P.shift (P.off A d) d := by
  constructor
  · intro i j s
    have e : i≠j := fun f => s (by simp [f])
    rw [P.block_sub,P.off_block h k,ite_eq_right e,sub_self]
  intro i j s
  rw [P.off_block h k]
  split_ifs with a
  · rfl
  exact h i j a s

theorem shifted {A : Mat r} {d : ℤ} (h : P.shift A d) : bracket P.G A=(d:ℝ) • A := by
  apply P.ext
  intro i j
  rw [P.degree,P.block_scale]
  by_cases e : (i.val:ℤ)-j.val=d
  · rw [show (i.val:ℝ)-j.val=d by exact_mod_cast e]
  rw [h i j e,smul_zero,smul_zero]

theorem commutes {A : Mat r} (h : P.shift A 0) (i : Fin n) : P.E i*A=A*P.E i := by
  rw [← P.row,← P.column]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : i=j
  · rw [e]
  have a : i.val≠j.val := fun u => e (Fin.ext u)
  rw [h i j (by omega),h j i (by omega)]

theorem signed {A : Mat r} (h : P.shift A (-1)) : A*P.J= -(P.J*A) := by
  apply P.ext
  intro i j
  rw [P.block_r,P.block_neg,P.block_l]
  by_cases e : (i.val:ℤ)-j.val= -1
  · rw [show j.val=i.val+1 by omega,pow_succ,mul_neg_one,neg_smul]
  simp [h i j e]
end Pieces


end SharpPeriods.SchmidSplit
