module

public import PeriodHodge.Grading
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Derivatives of the Hodge metric
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

namespace Grading

variable {U : Set ℂ} {r : ℕ} (F : Grading U r) {z : ℂ} (hz : z ∈ U)

include hz

theorem db_H : db F.H z = -(F.H z * F.S z + F.H z * F.S z) := by
  have e : (fun x => (F.H x)ᴴ) =ᶠ[𝓝 z] F.H :=
    Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun x hx => (F.pos x hx).isHermitian.eq)
  have h := w_congr I e
  rw [w_star I (F.smoothH z hz), Complex.star_def, conj_I] at h
  have h' : db F.H z = (dz F.H z)ᴴ := h.symm
  rw [h', F.metric z hz, conjTranspose_neg, conjTranspose_add, conjTranspose_mul,
    (F.pos z hz).isHermitian.eq, show (dz F.G z)ᴴ * F.H z = F.H z * F.S z from F.adj z hz]

theorem d_H : D 1 F.H z = -(F.H z * (F.T z + F.S z)) := by
  have h := dz_add_db F.H z
  rw [F.metric z hz, F.db_H hz] at h
  have k : D 1 F.H z + D 1 F.H z =
      -(F.H z * (F.T z + F.S z)) + -(F.H z * (F.T z + F.S z)) := by
    rw [← h, mul_add]
    unfold T
    abel
  apply smul_right_injective (Mat r) (two_ne_zero : (2 : ℂ) ≠ 0)
  simpa only [two_smul] using k

/-- The derivative of the lowering field is adjoint to the conjugate
derivative of the raising field. Metric variation cancels out. -/
theorem adj_dz : Adjoint (F.H z) (dz F.T z) (db F.S z) := by
  have e : (fun x => (F.T x)ᴴ * F.H x) =ᶠ[𝓝 z] (fun x => F.H x * F.S x) :=
    Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun x hx => F.adj x hx)
  have h := w_congr I e
  have t := F.smoothT hz
  have s := F.smoothS hz
  have m := F.smoothH z hz
  rw [w_mul _ t.star.diff m.diff, w_mul _ m.diff s.diff,
    w_star _ t, Complex.star_def, conj_I] at h
  have e' : (F.T z)ᴴ * db F.H z = db F.H z * F.S z := by
    rw [F.db_H hz, mul_neg, neg_mul, mul_add, add_mul, ← mul_assoc,
      show (F.T z)ᴴ * F.H z = F.H z * F.S z from F.adj z hz]
  change (F.T z)ᴴ * db F.H z + (dz F.T z)ᴴ * F.H z =
    F.H z * db F.S z + db F.H z * F.S z at h
  rw [e', add_comm] at h
  exact add_right_cancel h

end Grading

end SharpPeriods.Hodge
