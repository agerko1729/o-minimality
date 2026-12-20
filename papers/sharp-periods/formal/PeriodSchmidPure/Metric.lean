module

public import PeriodSchmidPure.Steps

@[expose] public section

/-!
# Taking the nilpotent logarithm of a polarization isometry
-/

noncomputable section

namespace SharpPeriods.SchmidPure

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
open Hodge (Flag upper Pure)
open SchmidScale (weight)
variable {n : ℕ} (F : Flag upper r n) {z : ℂ} (hz : z∈upper)


variable {A B Q N : Mat r}

theorem adj_power (h : Adjoint Q A B) (j : ℕ) : Adjoint Q (A^j) (B^j) := by
  induction j with
  | zero => simp [Adjoint]
  | succ j ih => rw [pow_succ A,pow_succ' B];exact ih.mul h

theorem adj_log (h : Adjoint Q A B) (j : ℕ) :
    Adjoint Q (AdmissibleLog.log j (A-1)) (AdmissibleLog.log j (B-1)) := by
  have v := h.sub (show Adjoint Q 1 1 by simp [Adjoint])
  unfold Adjoint AdmissibleLog.log
  rw [conjTranspose_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
    show ((A-1)^(i+1))ᴴ*Q=_ from adj_power v (i+1)]

theorem inverse (N : Mat r) : exp N*exp (-N)=1 := by
  rw [Matrix.exp_neg,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (isUnit_exp N))]

theorem skew (h : IsNilpotent N) (a : (exp N)ᴴ*Q*exp N=Q) : Adjoint Q N (-N) := by
  have v : Adjoint Q (exp N) (exp (-N)) := by
    unfold Adjoint
    calc
      _=((exp N)ᴴ*Q*exp N)*exp (-N) := by rw [mul_assoc,inverse,mul_one]
      _=_ := by rw [a]
  obtain ⟨j,hj⟩ := h
  have k : (-N)^j=0 := by rw [neg_pow,hj,mul_zero]
  have u := adj_log v j
  rwa [BoundaryDisc.finite_exp _ hj,BoundaryDisc.finite_exp _ k,AdmissibleLog.log_exp hj,
    AdmissibleLog.log_exp k] at u

theorem imaginary (a : Adjoint Q N (-N)) : Adjoint Q (Complex.I • N) (Complex.I • N) := by
  unfold Adjoint at *
  rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,smul_mul_assoc,mul_smul_comm,a,mul_neg,neg_smul_neg]

structure Deck (N : Mat r) : Prop where
  isometry : (exp N)ᴴ*F.Q*exp N=F.Q
  equivariant : ∀ z∈upper,∀ i≤n,exp N*F.P i z=F.P i (z+1)*exp N

theorem Deck.periodic (h : Deck F N) : SchmidNorm.Periodic F.grading (-N) := by
  intro z u
  change F.Q*F.J (z+1)=(exp (-N))ᴴ*(F.Q*F.J z)*exp (-N)
  have k : exp N*F.J z=F.J (z+1)*exp N :=
    Hodge.layers_intertwine _ _ _ (h.equivariant z u)
  have v : (exp (-N))ᴴ*F.Q=F.Q*exp N := by
    calc
      _=(exp (-N))ᴴ*((exp N)ᴴ*F.Q*exp N) := by rw [h.isometry]
      _=_ := by rw [← mul_assoc,← mul_assoc,← conjTranspose_mul,inverse,conjTranspose_one,one_mul]
  rw [← mul_assoc _ F.Q,v,mul_assoc F.Q,k,mul_assoc,mul_assoc,inverse,mul_one]


end SharpPeriods.SchmidPure
