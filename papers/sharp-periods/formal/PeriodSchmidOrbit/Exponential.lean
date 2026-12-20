module

public import PeriodSchmidSplit.Theorem
public import PeriodBoundaryDisc.Deck

@[expose] public section

/-!
# Conjugating a grading by a nilpotent operator of degree minus two
-/

noncomputable section

namespace SharpPeriods.SchmidOrbit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
variable {n : ℕ} (P : Pieces r n) {D Z : Mat r}



def grade (D Z : Mat r) := D+(Z+Z)
def Lowers (D Z : Mat r) := bracket D Z= -(Z+Z)

namespace Lowers
variable (h : Lowers D Z)
include h
theorem neg : Lowers D (-Z) := by
  unfold Lowers bracket at *
  rw [mul_neg,neg_mul,neg_sub_neg,← neg_sub,h]
  abel

theorem relation : bracket (grade D Z) (grade D (-Z))=
    grade D Z-grade D (-Z)+(grade D Z-grade D (-Z)) := by
  have e : D*Z=Z*D-(Z+Z) := by rw [sub_eq_add_neg,add_comm];exact sub_eq_iff_eq_add.mp h
  unfold bracket grade
  simp only [mul_add,add_mul,neg_mul,mul_neg,e]
  abel

theorem power (k : ℕ) : bracket D (Z^k)= -(k:ℚ) • (Z^k+Z^k) := by
  induction k with
  | zero => simp [bracket]
  | succ k ih =>
    have m : bracket D (Z^k*Z)=bracket D (Z^k)*Z+Z^k*bracket D Z := by unfold bracket;noncomm_ring
    rw [pow_succ,m,ih,show bracket D Z=_ from h,smul_mul_assoc,add_mul,mul_neg,mul_add,Nat.cast_succ,neg_add (k:ℚ) 1,add_smul,neg_one_smul]
end Lowers

def series (Z : Mat r) (k : ℕ) := ∑ i∈Finset.range k,(i.factorial:ℚ)⁻¹ • Z^i

theorem update (Z : Mat r) (k : ℕ) : series Z (k+1)=series Z k+(k.factorial:ℚ)⁻¹ • Z^k := by
  unfold series
  rw [Finset.sum_range_succ]

theorem increment (h : Lowers D Z) (k : ℕ) :
    grade D Z * series Z (k+1)-series Z (k+1)*D=(k.factorial:ℚ)⁻¹ • (Z^(k+1)+Z^(k+1)) := by
  induction k with
  | zero => simp [series,grade]
  | succ k ih =>
    have a : ((k+1).factorial:ℚ)⁻¹ * (k+1:ℕ)=(k.factorial:ℚ)⁻¹ := by
      rw [Nat.factorial_succ,Nat.cast_mul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
    have t : grade D Z * Z^(k+1)-Z^(k+1)*D=
        bracket D (Z^(k+1))+(Z^(k+1+1)+Z^(k+1+1)) := by
      rw [grade,add_mul,add_mul,pow_succ' Z (k+1),bracket]
      abel
    rw [update Z (k+1),mul_add,add_mul,add_sub_add_comm,ih,mul_smul_comm,smul_mul_assoc,← smul_sub,t,h.power,
      smul_add ((k+1).factorial:ℚ)⁻¹,smul_smul,mul_neg,a,neg_smul,← add_assoc,add_neg_cancel,zero_add]

theorem conjugate (h : Lowers D Z) (q : IsNilpotent Z) : grade D Z * exp Z=exp Z * D := by
  obtain ⟨k,v⟩ := q
  have w : Z^(k+1)=0 := by rw [pow_succ,v,zero_mul]
  rw [BoundaryDisc.finite_exp _ w,IsNilpotent.exp_eq_sum w]
  apply sub_eq_zero.mp
  change grade D Z * series Z (k+1)-series Z (k+1)*D=0
  rw [increment h,w,add_zero,smul_zero]


end SharpPeriods.SchmidOrbit
