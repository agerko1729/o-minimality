module

public import PeriodHodge.Curvature
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The logarithmic derivative of length in the Hodge metric
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

namespace Grading

variable {U : Set ℂ} {r : ℕ} (F : Grading U r) {z : ℂ} (hz : z ∈ U)

def outer (v : Fin r → ℂ) := vecMulVec v (star v)

/-- Squared length of a constant vector in the flat frame. -/
def lengthSq (v : Fin r → ℂ) (x : ℂ) := (outer v * F.H x).trace.re

private theorem outer_trace (v : Fin r → ℂ) (H : Mat r) :
    (outer v * H).trace = star v ⬝ᵥ H *ᵥ v := by
  rw [outer, trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private theorem outer_sq (v : Fin r → ℂ) (H : Mat r) :
    (outer v * H) * (outer v * H) = (outer v * H).trace • (outer v * H) := by
  rw [outer, vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_vecMulVec, dotProduct_comm]

theorem length_multiplier {M : Mat r} (hm : F.H (z + 1) = Mᴴ * F.H z * M)
    {v : Fin r → ℂ} {a : ℂ} (hv : M *ᵥ v = a • v) :
    F.lengthSq v (z + 1) = ‖a‖^2 * F.lengthSq v z := by
  have h : M * outer v * Mᴴ = ((‖a‖^2 : ℝ) : ℂ) • outer v := by
    rw [outer, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, hv, star_smul,
      smul_vecMulVec, vecMulVec_smul, smul_smul, Complex.star_def, Complex.mul_conj, Complex.sq_norm]
  rw [lengthSq, hm, ← mul_assoc, trace_mul_comm _ M, ← mul_assoc, ← mul_assoc,
    h, smul_mul_assoc, trace_smul, smul_eq_mul, mul_re, ofReal_im, ofReal_re, zero_mul, sub_zero]
  rfl

include hz

theorem length_pos {v : Fin r → ℂ} (hv : v ≠ 0) : 0 < F.lengthSq v z := by
  rw [lengthSq, outer_trace]
  exact (RCLike.pos_iff.mp ((F.pos z hz).dotProduct_mulVec_pos hv)).1

theorem length_smooth (v : Fin r → ℂ) : Smooth (F.lengthSq v) z :=
  (Smooth.trace (contDiffAt_const.mul (F.smoothH z hz))).real

theorem length_derivative (v : Fin r → ℂ) :
    D 1 (F.lengthSq v) z = -((outer v * F.H z) * (F.T z + F.S z)).trace.re := by
  have h : Smooth (fun _ : ℂ => outer v) z := contDiffAt_const
  have k := F.smoothH z hz
  have b := Smooth.trace (h.mul k)
  unfold lengthSq
  rw [d_re b.diff, d_trace _ (h.mul k), d_mul _ h.diff k.diff, d_const, zero_mul, add_zero,
    F.d_H hz, mul_neg, trace_neg, neg_re, mul_assoc]

/-- Trace Cauchy–Schwarz applied to the rank-one operator associated
to the vector. -/
theorem length_bound (v : Fin r → ℂ) :
    (D 1 (F.lengthSq v) z)^2 ≤ 4 * F.energy z * (F.lengthSq v z)^2 := by
  let H := F.H z
  let A := outer v * H
  let X := F.T z
  let Y := F.S z
  have hp : H.PosDef := F.pos z hz
  have hx : Adjoint H X Y := F.adj z hz
  have hy := hx.flip hp.isHermitian
  have ha : Adjoint H A A := by
    simp only [Adjoint, A, conjTranspose_mul, outer, conjTranspose_vecMulVec,
      star_star, hp.isHermitian.eq, mul_assoc]
  have hb : Adjoint H (X+Y) (X+Y) := by simpa only [add_comm Y X] using hx.add hy
  have h₁ : ((X+Y)*(X+Y)).trace.re ≤ 4 * (X*Y).trace.re := by
    have k := (hx.sub hy).nonneg hp
    simp only [sub_mul, mul_sub, add_mul, mul_add, trace_add, trace_sub,
      trace_mul_comm Y X, add_re, sub_re] at k ⊢
    linarith only [k]
  have h₂ : (A*A).trace.re ≤ (A.trace.re)^2 := by
    rw [show A*A = A.trace • A from outer_sq v H, trace_smul, smul_eq_mul, mul_re]
    linarith only [mul_self_nonneg A.trace.im]
  rw [F.length_derivative hz, neg_sq]
  exact (ha.schwarz hb hp).trans (by
    rw [mul_comm]
    exact mul_le_mul h₁ h₂ (ha.nonneg hp) (mul_nonneg (by norm_num) (hx.nonneg hp)))

end Grading

end SharpPeriods.Hodge
