module

public import PeriodSchmidScale.Theorem

@[expose] public section

/-!
# Truncation of the doubled exponential on primitive vectors
-/

noncomputable section

namespace SharpPeriods.SchmidPrimitive

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open SchmidOrbit (Keeps Lowers Orbit space)
variable {n : ℕ} {P : Pieces r n} {D Q Z : Mat r}



def coefficient (k : ℕ) : ℚ := (k.factorial : ℚ)⁻¹ * 2^k
theorem positive (k : ℕ) : 0<coefficient k := by unfold coefficient;positivity

theorem doubled (Z : Mat r) : exp Z*exp Z=exp ((2:ℚ) • Z) := by
  rw [two_smul,exp_add_of_commute _ _ (Commute.refl _)]

theorem undo (Z : Mat r) : exp Z*exp (-Z)=1 := by
  rw [← exp_add_of_commute _ _ (Commute.refl Z).neg_right,add_neg_cancel,NormedSpace.exp_zero]

theorem truncated (h : IsNilpotent Z) {k : ℕ} {x : Vec r} (a : Z^(k+1) *ᵥ x=0) :
    exp ((2:ℚ) • Z) *ᵥ x=∑ j∈Finset.range (k+1),coefficient j • (Z^j *ᵥ x) := by
  obtain ⟨m,y⟩ := h
  have z : ((2:ℚ) • Z)^(m+(k+1))=0 := by rw [smul_pow,pow_add Z,y,zero_mul,smul_zero]
  rw [BoundaryDisc.finite_exp _ z,IsNilpotent.exp_eq_sum z,sum_mulVec]
  simp only [smul_pow,smul_mulVec,smul_smul,coefficient]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j _ b
  have c : k+1≤j := by simpa using b
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le c
  rw [Nat.add_comm (k+1),pow_add Z,← mulVec_mulVec,a,mulVec_zero,smul_zero]

theorem reflected (h : IsNilpotent Z) {k : ℕ} {x : Vec r} (a : Z^(k+1) *ᵥ x=0) :
    exp Z *ᵥ x=∑ j∈Finset.range (k+1),coefficient j • (Z^j *ᵥ (exp (-Z) *ᵥ x)) := by
  have g : Commute Z (exp (-Z)) := (Commute.refl Z).neg_right.exp_right
  have e : Z^(k+1) *ᵥ (exp (-Z) *ᵥ x)=0 := by
    rw [mulVec_mulVec,(g.pow_left _).eq,← mulVec_mulVec,a,mulVec_zero]
  rw [← truncated h e,← doubled,mulVec_mulVec,mul_assoc,undo,mul_one]


end SharpPeriods.SchmidPrimitive
