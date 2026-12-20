module

public import PeriodSchmidPure.Pieces

@[expose] public section

/-!
# Kernel and fixed subspace of each step projection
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


abbrev level (n : ℕ) (p : ℤ) := min p.toNat (n+1)
theorem valid (j : Fin (n+1)) (p : ℤ) : level n p≤j.val ↔ p≤(j.val:ℤ) := by unfold level;omega

include hz
theorem from_upper (p : ℤ) (v : Vec r) (h : F.P (level n p) z *ᵥ v=v) :
    v∈(pieces F hz).top p := by
  intro i a
  change component F (z := z) _ *ᵥ v=0
  rw [← h,mulVec_mulVec,back F hz (min_le_right _ _) (Nat.lt_succ_iff.mp i.isLt),
    ite_eq_right (mt (valid i p).mp a),zero_mulVec]

theorem from_lower (p : ℤ) (v : Vec r) (h : F.P (level n p) z *ᵥ v=0) :
    v∈(pieces F hz).bottom p := by
  intro i a
  have x := back F hz (i := level n p) (min_le_right _ _) (Nat.lt_succ_iff.mp i.isLt)
  rw [ite_eq_left ((valid i p).mpr (le_of_not_gt a))] at x
  change component F (z := z) _ *ᵥ v=0
  rw [← x,← mulVec_mulVec,h,mulVec_zero]

omit hz
abbrev height (t : ℝ) := (t:ℂ)^2*Complex.I
theorem high {t : ℝ} (h : 1≤t) : height t∈upper := by
  change 0<((t:ℂ)^2*Complex.I).im
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,mul_one,mul_zero,add_zero]
  positivity

def family (t : ℝ) := if h : 1≤t then pieces F (high h) else pieces F Hodge.i_upper

theorem family_eq {t : ℝ} (h : 1≤t) : family F t=pieces F (high h) := by simp [family,h]

theorem left {t : ℝ} (h : 1≤t) (p : ℤ) (v : Vec r) (f : F.P (level n p) (height t) *ᵥ v=v) :
    v∈(family F t).top p := by rw [family_eq F h];exact from_upper F _ p v f

theorem right {t : ℝ} (h : 1≤t) (p : ℤ) (v : Vec r) (f : F.P (level n p) (height t) *ᵥ v=0) :
    v∈(family F t).bottom p := by rw [family_eq F h];exact from_lower F _ p v f


end SharpPeriods.SchmidPure
