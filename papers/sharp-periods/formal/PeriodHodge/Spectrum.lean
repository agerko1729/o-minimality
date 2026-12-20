module

public import PeriodHodge.Residue
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-!
# From monodromy to exponents

Every residue eigenvalue gives a monodromy eigenvalue. In particular,
quasi-unipotence forces rational exponents for any logarithmic frame.
-/

noncomputable section

open Matrix Module SharpPeriods.Exponential
open scoped Matrix.Norms.Operator

namespace SharpPeriods.Disc

variable {r : ℕ}

theorem eigenvalue_iff_root (B : Mat r) (b : ℂ) :
    (endo B).HasEigenvalue b ↔ B.charpoly.IsRoot b := by
  rw [End.hasEigenvalue_iff_isRoot_charpoly]
  change (toLin' B).charpoly.IsRoot b ↔ _
  rw [charpoly_toLin']

private theorem exp_eigenvalue {B : Mat r} {b : ℂ} (hb : (endo B).HasEigenvalue b) (u : ℂ) :
    (endo (NormedSpace.exp (u • B))).HasEigenvalue (Complex.exp (u * b)) := by
  obtain ⟨v, hv, hn⟩ := hb.exists_hasEigenvector
  have h : B *ᵥ v = b • v := End.mem_eigenspace_iff.mp hv
  have hk : (B - b • 1)^1 *ᵥ v = 0 := by rw [pow_one, sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]
  have he : u • B = (u * b) • 1 + u • (B - b • 1) := by
    rw [smul_sub, smul_smul, ← add_sub_assoc, add_sub_cancel_left]
  apply End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨End.mem_eigenspace_iff.mpr ?_, hn⟩
  change NormedSpace.exp (u • B) *ᵥ v = _
  rw [he, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
    scalar_exp, ← mulVec_mulVec, smul_mulVec, one_mulVec, exp_killed hk]
  simp

variable {A : ℂ → Mat r} {c : ℝ} (F : LogSolution A c)

theorem LogSolution.eigenvalue (ha : ContinuousAt A 0) {b : ℂ}
    (hb : (endo (A 0)).HasEigenvalue b) : (endo F.M).HasEigenvalue (Complex.exp (turn * b)) := by
  rw [eigenvalue_iff_root, F.charpoly ha, ← eigenvalue_iff_root]
  exact exp_eigenvalue hb turn

theorem rational_of_phase {b : ℂ} {k : ℕ} (hk : k ≠ 0) (hb : Complex.exp (turn * b)^k = 1) :
    ∃ x : ℚ, (x : ℂ) = b := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_zero] at hb
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hb
  rw [zero_add] at hn
  change (k : ℂ) * (turn * b) = (n : ℂ) * turn at hn
  have h : b * (k : ℂ) = n := mul_right_cancel₀ turn_ne_zero (by rw [← hn]; ring)
  refine ⟨n / (k : ℚ), ?_⟩
  push_cast
  exact (div_eq_iff (by exact_mod_cast hk)).mpr h.symm

theorem LogSolution.rational (ha : ContinuousAt A 0) (hq : QuasiUnipotent F.M)
    {b : ℂ} (hb : (endo (A 0)).HasEigenvalue b) : ∃ x : ℚ, (x : ℂ) = b := by
  obtain ⟨k, hk, he⟩ := hq.eigenvalue (F.eigenvalue ha hb)
  exact rational_of_phase hk he

end SharpPeriods.Disc
